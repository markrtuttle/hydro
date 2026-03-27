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

/// Expand a `sliced! { ... }` block into a plain block with comments marking the structure.
///
/// The expansion:
/// 1. `let name = use(collection, nondet!(...));` → `let name = collection;`
///    (with a comment noting this was a batched input)
/// 2. `let mut name = use::state_null::<Type>();` → `let mut name: Type = Default::default();`
///    (with a comment noting this is carried state, initially empty)
/// 3. `let mut name = use::state(|l| init);` → `let mut name = init;`
/// 4. The body is kept as-is (with recursive q!/nondet! extraction)
/// 5. The whole thing is wrapped in a block that returns (body_result, state_tuple)
///
/// For Verus, the key insight is that this becomes a pure function:
///   fn tick_body(batch: Vec<Input>, state: State) -> (Output, State)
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
                        // `let mut name = use::state_null::<Type>();` or `let mut name = use::state(...);`
                        let mut_token = iter.next().unwrap(); // consume `mut`
                        if let Some(TokenTree::Ident(name_ident)) = iter.next() {
                            let name = name_ident.to_string();
                            // consume `=`
                            consume_punct(&mut iter, '=');
                            // consume `use`
                            if matches!(iter.peek(), Some(TokenTree::Ident(i)) if i.to_string() == "use")
                            {
                                iter.next(); // consume `use`
                                             // consume `::`
                                consume_punct(&mut iter, ':');
                                consume_punct(&mut iter, ':');
                                // Now we have either `state_null::<Type>()` or `state(...)`
                                if let Some(TokenTree::Ident(style_ident)) = iter.next() {
                                    let style = style_ident.to_string();
                                    if style == "state_null" {
                                        // consume `::<Type>`
                                        consume_punct(&mut iter, ':');
                                        consume_punct(&mut iter, ':');
                                        // consume `<Type>`
                                        let type_tokens = consume_angle_brackets(&mut iter);
                                        // consume `()`
                                        if matches!(iter.peek(), Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis)
                                        {
                                            iter.next();
                                        }
                                        // consume `;`
                                        consume_punct(&mut iter, ';');
                                        states.push((name, type_tokens, true));
                                        continue;
                                    } else if style == "state" {
                                        // consume `(|l| init)` or `(init_fn)`
                                        if let Some(TokenTree::Group(group)) = iter.next() {
                                            let init_tokens = group.stream();
                                            // consume `;`
                                            consume_punct(&mut iter, ';');
                                            states.push((name, init_tokens, false));
                                            continue;
                                        }
                                    }
                                }
                            }
                            // If we get here, it's a regular `let mut` in the body
                            body_tokens.extend(std::iter::once(tt)); // `let`
                            body_tokens.extend(std::iter::once(mut_token)); // `mut`
                            body_tokens.extend(std::iter::once(TokenTree::Ident(name_ident)));
                            continue;
                        }
                    } else {
                        // `let name = use(collection, nondet!(...));`
                        let name_str = next_ident.to_string();
                        let name_ident = iter.next().unwrap(); // consume name

                        // Check if this is a `use(...)` pattern
                        // consume `=`
                        if matches!(iter.peek(), Some(TokenTree::Punct(p)) if p.as_char() == '=') {
                            iter.next(); // consume `=`
                            if matches!(iter.peek(), Some(TokenTree::Ident(i)) if i.to_string() == "use")
                            {
                                iter.next(); // consume `use`

                                // Check for `use(...)` vs `use::style(...)`
                                if matches!(iter.peek(), Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis)
                                {
                                    let group = iter.next().unwrap();
                                    if let TokenTree::Group(g) = group {
                                        // Parse: collection, nondet!(...)
                                        let collection = extract_first_arg(g.stream());
                                        // consume `;`
                                        consume_punct(&mut iter, ';');
                                        uses.push((name_str, collection));
                                        continue;
                                    }
                                } else if matches!(iter.peek(), Some(TokenTree::Punct(p)) if p.as_char() == ':')
                                {
                                    // `use::style(...)` — consume `::style(...)`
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
                            // Not a use(...) — it's a regular let in the body
                            body_tokens.extend(quote! { let #name_ident = });
                            continue;
                        }
                        // No `=` — just a `let name;` or similar
                        body_tokens.extend(std::iter::once(tt));
                        body_tokens.extend(std::iter::once(name_ident));
                        continue;
                    }
                }
            }
        }

        // Everything else is body
        body_tokens.extend(std::iter::once(tt));
    }

    // Now generate the output block
    let transformed_body = transform_tokens(body_tokens);

    // Generate use bindings as comments + let statements
    let mut result = TokenStream::new();

    // Comment header
    result.extend(quote! {
        /* === sliced! expansion === */
    });

    // Use bindings: `let name = collection;`
    for (name, collection) in &uses {
        let name_ident = format_ident!("{}", name);
        let transformed_collection = transform_tokens(collection.clone());
        result.extend(quote! {
            /* batched input (was: use(collection, nondet!(...))) */
            let #name_ident = #transformed_collection;
        });
    }

    // State bindings
    for (name, type_or_init, is_null) in &states {
        let name_ident = format_ident!("{}", name);
        if *is_null {
            let type_tokens = transform_tokens(type_or_init.clone());
            result.extend(quote! {
                /* carried state, initially empty (was: use::state_null) */
                let mut #name_ident : #type_tokens = Default::default();
            });
        } else {
            let init_tokens = transform_tokens(type_or_init.clone());
            result.extend(quote! {
                /* carried state with initial value (was: use::state) */
                let mut #name_ident = #init_tokens;
            });
        }
    }

    // Body
    result.extend(transformed_body);

    // Wrap in a block
    let block = proc_macro2::Group::new(Delimiter::Brace, result);
    TokenStream::from(TokenTree::Group(block))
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
