//! Core extraction logic for transforming Hydro code into Verus-compatible Rust.
//!
//! The main transformations are:
//! - `sliced! { ... }` → plain tick body function + cycle plumbing
//! - `q!(|args| body)` / `q!(move |args| body)` → just `|args| body`
//! - `q!(expr)` → just `expr`
//! - `nondet!(...)` → removed (it's a marker, not logic)
//! - `manual_proof!(...)` → removed

use proc_macro2::{Delimiter, TokenStream, TokenTree};
use quote::{format_ident, quote, ToTokens};

/// Top-level entry point: extract an entire file.
pub fn extract_file(file: &syn::File) -> TokenStream {
    let source = file.into_token_stream();
    transform_tokens(source)
}

/// Recursively walk a token stream, applying transformations.
fn transform_tokens(tokens: TokenStream) -> TokenStream {
    let mut output = TokenStream::new();
    let mut iter = tokens.into_iter().peekable();

    while let Some(tt) = iter.next() {
        match &tt {
            TokenTree::Ident(ident) => {
                let name = ident.to_string();
                match name.as_str() {
                    "sliced" => {
                        // Check if next token is `!`
                        if matches!(iter.peek(), Some(TokenTree::Punct(p)) if p.as_char() == '!') {
                            iter.next(); // consume `!`
                            if let Some(TokenTree::Group(group)) = iter.next() {
                                let expanded = expand_sliced(group.stream());
                                output.extend(expanded);
                                continue;
                            }
                        }
                        output.extend(std::iter::once(tt));
                    }
                    "q" => {
                        // Check if next token is `!`
                        if matches!(iter.peek(), Some(TokenTree::Punct(p)) if p.as_char() == '!') {
                            iter.next(); // consume `!`
                            if let Some(TokenTree::Group(group)) = iter.next() {
                                let extracted = extract_q_macro(group.stream());
                                output.extend(extracted);
                                continue;
                            }
                        }
                        output.extend(std::iter::once(tt));
                    }
                    "nondet" => {
                        // Check if next token is `!`
                        if matches!(iter.peek(), Some(TokenTree::Punct(p)) if p.as_char() == '!') {
                            iter.next(); // consume `!`
                            if let Some(TokenTree::Group(_)) = iter.next() {
                                // Drop the nondet!(...) entirely — it's a marker
                                continue;
                            }
                        }
                        output.extend(std::iter::once(tt));
                    }
                    "manual_proof" => {
                        // Check if next token is `!`
                        if matches!(iter.peek(), Some(TokenTree::Punct(p)) if p.as_char() == '!') {
                            iter.next(); // consume `!`
                            if let Some(TokenTree::Group(_)) = iter.next() {
                                // Drop manual_proof!(...) entirely
                                continue;
                            }
                        }
                        output.extend(std::iter::once(tt));
                    }
                    _ => {
                        output.extend(std::iter::once(tt));
                    }
                }
            }
            TokenTree::Group(group) => {
                let inner = transform_tokens(group.stream());
                let mut new_group = proc_macro2::Group::new(group.delimiter(), inner);
                new_group.set_span(group.span());
                output.extend(std::iter::once(TokenTree::Group(new_group)));
            }
            _ => {
                output.extend(std::iter::once(tt));
            }
        }
    }

    output
}

/// Extract the body of a `q!(...)` macro invocation.
///
/// `q!(move |args| body)` → `move |args| body`
/// `q!(|args| body)` → `|args| body`
/// `q!(expr)` → `expr`
///
/// Also handles the `commutative = manual_proof!(...)` annotations by stripping them.
fn extract_q_macro(tokens: TokenStream) -> TokenStream {
    // Strip trailing `, commutative = manual_proof!(...)` and similar property annotations
    let stripped = strip_property_annotations(tokens);
    // Recursively transform any nested macros
    transform_tokens(stripped)
}

/// Expand a `sliced! { ... }` block.
///
/// Produces TWO things:
/// 1. A top-level function `__sliced_tick_body_N` containing the tick body logic
/// 2. An inline block that calls that function
///
/// The function takes as parameters:
/// - Each `use(...)` input (the batched collection)
/// - Each `use::state_null` / `use::state` variable (the carried state)
/// - Each free variable captured from the enclosing scope
///
/// It returns a tuple of (body_result, state1, state2, ...).
///
/// We use a static counter to generate unique function names.
static SLICED_COUNTER: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

fn expand_sliced(tokens: TokenStream) -> TokenStream {
    let mut uses: Vec<(String, TokenStream)> = Vec::new(); // (name, collection_expr)
    let mut states: Vec<(String, TokenStream, bool)> = Vec::new(); // (name, type_or_init, is_null)
    let mut body_tokens = TokenStream::new();

    // Parse the sliced! body into uses, states, and body
    let mut iter = tokens.into_iter().peekable();

    while let Some(tt) = iter.next() {
        // Look for `let` keyword
        if let TokenTree::Ident(ref ident) = tt {
            if ident.to_string() == "let" {
                // Check for `let mut` (state) vs `let` (use)
                if let Some(TokenTree::Ident(next_ident)) = iter.peek() {
                    if next_ident.to_string() == "mut" {
                        let mut_token = iter.next().unwrap();
                        if let Some(TokenTree::Ident(name_ident)) = iter.next() {
                            let name = name_ident.to_string();
                            consume_punct(&mut iter, '=');
                            if matches!(iter.peek(), Some(TokenTree::Ident(i)) if i.to_string() == "use")
                            {
                                iter.next();
                                consume_punct(&mut iter, ':');
                                consume_punct(&mut iter, ':');
                                if let Some(TokenTree::Ident(style_ident)) = iter.next() {
                                    let style = style_ident.to_string();
                                    if style == "state_null" {
                                        consume_punct(&mut iter, ':');
                                        consume_punct(&mut iter, ':');
                                        let type_tokens = consume_angle_brackets(&mut iter);
                                        if matches!(iter.peek(), Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis)
                                        {
                                            iter.next();
                                        }
                                        consume_punct(&mut iter, ';');
                                        states.push((name, type_tokens, true));
                                        continue;
                                    } else if style == "state" {
                                        if let Some(TokenTree::Group(group)) = iter.next() {
                                            let init_tokens = group.stream();
                                            consume_punct(&mut iter, ';');
                                            states.push((name, init_tokens, false));
                                            continue;
                                        }
                                    }
                                }
                            }
                            body_tokens.extend(std::iter::once(tt));
                            body_tokens.extend(std::iter::once(mut_token));
                            body_tokens.extend(std::iter::once(TokenTree::Ident(name_ident)));
                            continue;
                        }
                    } else {
                        let name_str = next_ident.to_string();
                        let name_ident = iter.next().unwrap();
                        if matches!(iter.peek(), Some(TokenTree::Punct(p)) if p.as_char() == '=') {
                            iter.next();
                            if matches!(iter.peek(), Some(TokenTree::Ident(i)) if i.to_string() == "use")
                            {
                                iter.next();
                                if matches!(iter.peek(), Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis)
                                {
                                    let group = iter.next().unwrap();
                                    if let TokenTree::Group(g) = group {
                                        let collection = extract_first_arg(g.stream());
                                        consume_punct(&mut iter, ';');
                                        uses.push((name_str, collection));
                                        continue;
                                    }
                                } else if matches!(iter.peek(), Some(TokenTree::Punct(p)) if p.as_char() == ':')
                                {
                                    consume_punct(&mut iter, ':');
                                    consume_punct(&mut iter, ':');
                                    if let Some(TokenTree::Ident(_style)) = iter.next() {
                                        if let Some(TokenTree::Group(g)) = iter.next() {
                                            let collection = extract_first_arg(g.stream());
                                            consume_punct(&mut iter, ';');
                                            uses.push((name_str, collection));
                                            continue;
                                        }
                                    }
                                }
                            }
                            body_tokens.extend(quote! { let #name_ident = });
                            continue;
                        }
                        body_tokens.extend(std::iter::once(tt));
                        body_tokens.extend(std::iter::once(name_ident));
                        continue;
                    }
                }
            }
        }
        body_tokens.extend(std::iter::once(tt));
    }

    let transformed_body = transform_tokens(body_tokens);

    // Collect all identifiers defined in the body (let bindings)
    let body_defined = collect_let_bindings(&transformed_body);

    // Collect all identifiers used in the body
    let body_used = collect_identifiers(&transformed_body);

    // Free variables = used but not defined in body, and not a use/state name, and not a keyword
    let use_names: std::collections::HashSet<String> =
        uses.iter().map(|(n, _)| n.clone()).collect();
    let state_names: std::collections::HashSet<String> =
        states.iter().map(|(n, _, _)| n.clone()).collect();

    let free_vars: Vec<String> = body_used
        .into_iter()
        .filter(|id| {
            !body_defined.contains(id)
                && !use_names.contains(id)
                && !state_names.contains(id)
                && !is_rust_keyword_or_builtin(id)
                && id != "_"
                && !id.starts_with('_')
        })
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .collect();

    // Warn if any free variable appears to be mutated in the body
    let mutated = check_syntactic_mutation(&transformed_body, &free_vars);
    for name in &mutated {
        eprintln!(
            "warning: free variable `{}` appears to be mutated in sliced! body; \
             mutations to free variables are not propagated back to the caller",
            name
        );
    }

    // Generate unique function name
    let counter = SLICED_COUNTER.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    let fn_name = format_ident!("__sliced_tick_body_{}", counter);

    // Build function parameters
    let use_params: Vec<TokenStream> = uses
        .iter()
        .map(|(name, _)| {
            let id = format_ident!("{}", name);
            quote! { #id: _ }
        })
        .collect();

    let state_params: Vec<TokenStream> = states
        .iter()
        .map(|(name, type_or_init, is_null)| {
            let id = format_ident!("{}", name);
            if *is_null {
                let ty = transform_tokens(type_or_init.clone());
                quote! { mut #id: #ty }
            } else {
                quote! { mut #id: _ }
            }
        })
        .collect();

    let free_params: Vec<TokenStream> = free_vars
        .iter()
        .map(|name| {
            let id = format_ident!("{}", name);
            quote! { #id: &_ }
        })
        .collect();

    // Build the return: (body_result, state1, state2, ...)
    let state_return_idents: Vec<proc_macro2::Ident> = states
        .iter()
        .map(|(name, _, _)| format_ident!("{}", name))
        .collect();

    // Generate the top-level function
    let all_params: Vec<&TokenStream> = use_params
        .iter()
        .chain(state_params.iter())
        .chain(free_params.iter())
        .collect();

    // Generate dereference bindings for free variables so the body can use them by value
    let free_deref_bindings: Vec<TokenStream> = free_vars
        .iter()
        .map(|name| {
            let id = format_ident!("{}", name);
            quote! { let #id = *#id; }
        })
        .collect();

    let tick_fn = if states.is_empty() {
        quote! {
            /* Extracted tick body function */
            fn #fn_name(#(#all_params),*) -> _ {
                #(#free_deref_bindings)*
                #transformed_body
            }
        }
    } else {
        quote! {
            /* Extracted tick body function */
            fn #fn_name(#(#all_params),*) -> (_, #(#state_return_idents),*) {
                #(#free_deref_bindings)*
                let __body_result = { #transformed_body };
                (__body_result, #(#state_return_idents),*)
            }
        }
    };

    // Generate the inline call site
    let use_args: Vec<TokenStream> = uses
        .iter()
        .map(|(_, collection)| transform_tokens(collection.clone()))
        .collect();

    let state_init_args: Vec<TokenStream> = states
        .iter()
        .map(|(_, type_or_init, is_null)| {
            if *is_null {
                quote! { Default::default() }
            } else {
                let init = transform_tokens(type_or_init.clone());
                quote! { #init }
            }
        })
        .collect();

    let free_args: Vec<TokenStream> = free_vars
        .iter()
        .map(|name| {
            let id = format_ident!("{}", name);
            quote! { &#id }
        })
        .collect();

    let all_args: Vec<&TokenStream> = use_args
        .iter()
        .chain(state_init_args.iter())
        .chain(free_args.iter())
        .collect();

    let state_idents: Vec<proc_macro2::Ident> = states
        .iter()
        .map(|(name, _, _)| format_ident!("{}", name))
        .collect();

    let call_site = if states.is_empty() {
        quote! {
            {
                #tick_fn
                #fn_name(#(#all_args),*)
            }
        }
    } else {
        quote! {
            {
                #tick_fn
                let (__result, #(#state_idents),*) = #fn_name(#(#all_args),*);
                __result
            }
        }
    };

    call_site
}

/// Check if any free variable appears to be syntactically mutated in the body.
///
/// Looks for patterns like:
/// - `var = ...` (assignment)
/// - `var += ...`, `var -= ...`, etc. (compound assignment)
/// - `&mut var` (mutable borrow)
/// - `let mut var` (rebinding as mutable)
///
/// This is a best-effort syntactic check — it may miss mutations through method calls.
fn check_syntactic_mutation(
    tokens: &TokenStream,
    free_vars: &[String],
) -> Vec<String> {
    let free_set: std::collections::HashSet<&str> =
        free_vars.iter().map(|s| s.as_str()).collect();
    let mut mutated = std::collections::BTreeSet::new();
    check_mutation_inner(tokens, &free_set, &mut mutated);
    mutated.into_iter().collect()
}

fn check_mutation_inner(
    tokens: &TokenStream,
    free_vars: &std::collections::HashSet<&str>,
    mutated: &mut std::collections::BTreeSet<String>,
) {
    let mut iter = tokens.clone().into_iter().peekable();
    let mut prev_was_mut = false;
    let mut prev_was_amp_mut = false; // saw `&` then `mut`

    while let Some(tt) = iter.next() {
        match &tt {
            TokenTree::Ident(ident) => {
                let name = ident.to_string();
                if name == "mut" {
                    prev_was_mut = true;
                    continue;
                }
                if free_vars.contains(name.as_str()) {
                    // Check: `let mut free_var` or `&mut free_var`
                    if prev_was_mut || prev_was_amp_mut {
                        mutated.insert(name.clone());
                    }
                    // Check: `free_var =`, `free_var +=`, `free_var -=`, etc.
                    if let Some(TokenTree::Punct(p)) = iter.peek() {
                        let ch = p.as_char();
                        if ch == '=' || ch == '+' || ch == '-' || ch == '*' || ch == '/' {
                            // Could be `=`, `+=`, `-=`, `*=`, `/=`
                            // For `=`, make sure it's not `==`
                            let spacing = p.spacing();
                            if ch == '=' && spacing == proc_macro2::Spacing::Joint {
                                // `==` — not an assignment
                            } else if ch == '='  {
                                // `= ` — assignment
                                mutated.insert(name.clone());
                            } else if spacing == proc_macro2::Spacing::Joint {
                                // `+=`, `-=`, etc. — compound assignment
                                mutated.insert(name.clone());
                            }
                        }
                    }
                }
                prev_was_mut = false;
                prev_was_amp_mut = false;
            }
            TokenTree::Punct(p) if p.as_char() == '&' => {
                // Check for `& mut`
                if prev_was_mut {
                    prev_was_mut = false;
                }
                // Peek ahead for `mut`
                if let Some(TokenTree::Ident(next)) = iter.peek() {
                    if next.to_string() == "mut" {
                        prev_was_amp_mut = true;
                        iter.next(); // consume `mut`
                        continue;
                    }
                }
                prev_was_mut = false;
                prev_was_amp_mut = false;
            }
            TokenTree::Group(g) => {
                check_mutation_inner(&g.stream(), free_vars, mutated);
                prev_was_mut = false;
                prev_was_amp_mut = false;
            }
            _ => {
                prev_was_mut = false;
                prev_was_amp_mut = false;
            }
        }
    }
}

/// Collect identifiers that appear in `let` bindings or closure parameters in a token stream.
fn collect_let_bindings(tokens: &TokenStream) -> std::collections::HashSet<String> {
    let mut result = std::collections::HashSet::new();
    let mut iter = tokens.clone().into_iter().peekable();

    while let Some(tt) = iter.next() {
        match &tt {
            TokenTree::Ident(ident) if ident.to_string() == "let" => {
                // Skip optional `mut`
                if let Some(TokenTree::Ident(next)) = iter.peek() {
                    if next.to_string() == "mut" {
                        iter.next();
                    }
                }
                if let Some(TokenTree::Ident(name)) = iter.next() {
                    result.insert(name.to_string());
                }
            }
            TokenTree::Group(g) => {
                // Check if this group is preceded by `|` (closure params)
                // We handle closure params by scanning for `|params| body` patterns
                if g.delimiter() == Delimiter::Brace || g.delimiter() == Delimiter::Parenthesis {
                    result.extend(collect_let_bindings(&g.stream()));
                }
            }
            // Detect closure parameters: `|a, b, c|` or `|(a, b)|`
            TokenTree::Punct(p) if p.as_char() == '|' => {
                // Collect identifiers until the closing `|`
                while let Some(next) = iter.peek() {
                    match next {
                        TokenTree::Punct(p2) if p2.as_char() == '|' => {
                            iter.next(); // consume closing `|`
                            break;
                        }
                        TokenTree::Ident(id) => {
                            let name = id.to_string();
                            if name != "mut" && name != "_" {
                                result.insert(name);
                            }
                            iter.next();
                        }
                        TokenTree::Group(g) => {
                            // Destructuring pattern like |(a, b)|
                            result.extend(collect_pattern_idents(&g.stream()));
                            iter.next();
                        }
                        _ => {
                            iter.next();
                        }
                    }
                }
            }
            TokenTree::Ident(ident)
                if ident.to_string() == "Ok"
                    || ident.to_string() == "Err"
                    || ident.to_string() == "Some" =>
            {
                // Collect pattern bindings from Ok(v), Err(e), Some(x)
                if let Some(TokenTree::Group(g)) = iter.peek() {
                    result.extend(collect_pattern_idents(&g.stream()));
                    // Don't consume — let the normal iteration handle it
                }
            }
            // Detect match arm patterns: `Ok(v) =>` or `Err(e) =>`
            // We look for `=>` and collect identifiers from the preceding pattern
            TokenTree::Punct(p) if p.as_char() == '=' => {
                if let Some(TokenTree::Punct(p2)) = iter.peek() {
                    if p2.as_char() == '>' {
                        // This is `=>`. The pattern was before this, already scanned.
                        // We can't easily go back, so we handle this differently.
                    }
                }
            }
            _ => {}
        }
    }

    result
}

/// Collect all identifiers used in a token stream.
fn collect_identifiers(tokens: &TokenStream) -> std::collections::HashSet<String> {
    let mut result = std::collections::HashSet::new();

    for tt in tokens.clone() {
        match tt {
            TokenTree::Ident(ident) => {
                result.insert(ident.to_string());
            }
            TokenTree::Group(g) => {
                result.extend(collect_identifiers(&g.stream()));
            }
            _ => {}
        }
    }

    result
}

/// Check if an identifier is a Rust keyword or common builtin that shouldn't
/// be treated as a free variable.
fn is_rust_keyword_or_builtin(s: &str) -> bool {
    matches!(
        s,
        "if" | "else"
            | "let"
            | "mut"
            | "fn"
            | "return"
            | "true"
            | "false"
            | "match"
            | "Ok"
            | "Err"
            | "Some"
            | "None"
            | "move"
            | "self"
            | "Self"
            | "super"
            | "crate"
            | "pub"
            | "use"
            | "mod"
            | "struct"
            | "enum"
            | "impl"
            | "trait"
            | "where"
            | "for"
            | "while"
            | "loop"
            | "break"
            | "continue"
            | "as"
            | "in"
            | "ref"
            | "type"
            | "const"
            | "static"
            | "async"
            | "await"
            | "dyn"
            | "unsafe"
            | "extern"
            // Common method names and types that aren't free variables
            | "clone"
            | "into_keyed"
            | "fold"
            | "filter"
            | "filter_map"
            | "filter_not_in"
            | "keys"
            | "entries"
            | "chain"
            | "anti_join"
            | "is_ok"
            | "Default"
            | "default"
    )
}

/// Collect identifiers from a pattern (e.g., inside Ok(v), (a, b), etc.)
fn collect_pattern_idents(tokens: &TokenStream) -> std::collections::HashSet<String> {
    let mut result = std::collections::HashSet::new();
    for tt in tokens.clone() {
        match tt {
            TokenTree::Ident(id) => {
                let name = id.to_string();
                if !is_rust_keyword_or_builtin(&name) && name != "_" && !name.starts_with('_') {
                    result.insert(name);
                }
            }
            TokenTree::Group(g) => {
                result.extend(collect_pattern_idents(&g.stream()));
            }
            _ => {}
        }
    }
    result
}

/// Consume a specific punctuation character from the iterator.
fn consume_punct(iter: &mut std::iter::Peekable<impl Iterator<Item = TokenTree>>, ch: char) {
    if matches!(iter.peek(), Some(TokenTree::Punct(p)) if p.as_char() == ch) {
        iter.next();
    }
}

/// Consume angle-bracketed tokens `<...>`, handling nesting.
fn consume_angle_brackets(
    iter: &mut std::iter::Peekable<impl Iterator<Item = TokenTree>>,
) -> TokenStream {
    let mut result = TokenStream::new();
    // consume `<`
    if matches!(iter.peek(), Some(TokenTree::Punct(p)) if p.as_char() == '<') {
        iter.next();
    }

    let mut depth = 1;
    while depth > 0 {
        if let Some(tt) = iter.next() {
            match &tt {
                TokenTree::Punct(p) if p.as_char() == '<' => {
                    depth += 1;
                    result.extend(std::iter::once(tt));
                }
                TokenTree::Punct(p) if p.as_char() == '>' => {
                    depth -= 1;
                    if depth > 0 {
                        result.extend(std::iter::once(tt));
                    }
                }
                _ => {
                    result.extend(std::iter::once(tt));
                }
            }
        } else {
            break;
        }
    }

    result
}

/// Extract the first argument from a comma-separated argument list.
/// e.g., from `responses.clone(), nondet!(...)` extracts `responses.clone()`
fn extract_first_arg(tokens: TokenStream) -> TokenStream {
    let mut result = TokenStream::new();
    let mut depth = 0;

    for tt in tokens {
        match &tt {
            TokenTree::Punct(p) if p.as_char() == ',' && depth == 0 => {
                // Found the comma separating first arg from rest — stop
                break;
            }
            TokenTree::Group(_g) => {
                depth += 1;
                result.extend(std::iter::once(tt));
                // Groups auto-balance, so we don't need to track closing
                // Actually groups are already balanced in proc_macro2
                depth -= 1;
            }
            _ => {
                result.extend(std::iter::once(tt));
            }
        }
    }

    result
}

/// Strip property annotations like `, commutative = manual_proof!(...)` from a token stream.
/// These appear in fold/reduce closures.
fn strip_property_annotations(tokens: TokenStream) -> TokenStream {
    let mut output = TokenStream::new();
    let mut iter = tokens.into_iter().peekable();

    while let Some(tt) = iter.next() {
        match &tt {
            TokenTree::Ident(ident) => {
                let name = ident.to_string();
                if name == "commutative" || name == "idempotent" {
                    // Check if followed by `= manual_proof!(...)`
                    // Skip: ident `=` manual_proof `!` (...)
                    if matches!(iter.peek(), Some(TokenTree::Punct(p)) if p.as_char() == '=') {
                        iter.next(); // consume `=`
                                     // consume `manual_proof`
                        if matches!(iter.peek(), Some(TokenTree::Ident(i)) if i.to_string() == "manual_proof")
                        {
                            iter.next(); // consume `manual_proof`
                                         // consume `!`
                            if matches!(iter.peek(), Some(TokenTree::Punct(p)) if p.as_char() == '!')
                            {
                                iter.next(); // consume `!`
                                             // consume `(...)`
                                if matches!(iter.peek(), Some(TokenTree::Group(_))) {
                                    iter.next(); // consume group
                                }
                            }
                        }
                        continue;
                    }
                }
                output.extend(std::iter::once(tt));
            }
            // Strip commas that precede property annotations
            // (we'll clean up trailing commas in a second pass if needed)
            TokenTree::Punct(p) if p.as_char() == ',' => {
                // Peek ahead to see if next is a property annotation
                if matches!(iter.peek(), Some(TokenTree::Ident(i)) if i.to_string() == "commutative" || i.to_string() == "idempotent")
                {
                    // Don't emit this comma — the annotation will be stripped
                    continue;
                }
                output.extend(std::iter::once(tt));
            }
            _ => {
                output.extend(std::iter::once(tt));
            }
        }
    }

    output
}
