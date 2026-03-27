use vstd::prelude::*;
verus! {

pub struct Response {
    pub key: int,
    pub is_ok: bool,
}

pub open spec fn tc(s: Seq<Response>, k: int) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else if s.last().key == k {
        tc(s.drop_last(), k) + 1
    } else {
        tc(s.drop_last(), k)
    }
}

pub open spec fn sc(s: Seq<Response>, k: int) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else if s.last().key == k && s.last().is_ok {
        sc(s.drop_last(), k) + 1
    } else {
        sc(s.drop_last(), k)
    }
}

proof fn l_tc(s1: Seq<Response>, s2: Seq<Response>, k: int)
    ensures
        tc(s1 + s2, k) == tc(s1, k) + tc(s2, k),
    decreases s2.len(),
{
    if s2.len() == 0 {
        assert(s1 + s2 =~= s1);
    } else {
        assert((s1 + s2).drop_last() =~= s1 + s2.drop_last());
        l_tc(s1, s2.drop_last(), k);
    }
}

proof fn l_sc(s1: Seq<Response>, s2: Seq<Response>, k: int)
    ensures
        sc(s1 + s2, k) == sc(s1, k) + sc(s2, k),
    decreases s2.len(),
{
    if s2.len() == 0 {
        assert(s1 + s2 =~= s1);
    } else {
        assert((s1 + s2).drop_last() =~= s1 + s2.drop_last());
        l_sc(s1, s2.drop_last(), k);
    }
}

pub open spec fn bnd(a: Seq<Response>, m: nat) -> bool {
    forall|k: int| tc(a, k) <= m
}

pub open spec fn refq(a: Seq<Response>, mn: nat) -> Set<int> {
    Set::new(|k: int| sc(a, k) >= mn)
}

pub open spec fn gz(m: Map<int, nat>, k: int) -> nat {
    if m.contains_key(k) {
        m[k]
    } else {
        0
    }
}

pub struct CS {
    pub sm: Map<int, nat>,
    pub tm: Map<int, nat>,
    pub em: Set<int>,
}

pub open spec fn cs0() -> CS {
    CS { sm: Map::empty(), tm: Map::empty(), em: Set::empty() }
}

pub open spec fn cstp(st: CS, r: Response, mn: nat, mx: nat) -> CS {
    let os = gz(st.sm, r.key);
    let ot = gz(st.tm, r.key);
    let ns = if r.is_ok {
        os + 1
    } else {
        os
    };
    let nt = ot + 1;
    let ne = if ns >= mn && !st.em.contains(r.key) {
        st.em.insert(r.key)
    } else {
        st.em
    };
    if nt >= mx {
        CS { sm: st.sm.remove(r.key), tm: st.tm.remove(r.key), em: ne }
    } else {
        CS { sm: st.sm.insert(r.key, ns), tm: st.tm.insert(r.key, nt), em: ne }
    }
}

pub open spec fn crn(st: CS, s: Seq<Response>, mn: nat, mx: nat) -> CS
    decreases s.len(),
{
    if s.len() == 0 {
        st
    } else {
        cstp(crn(st, s.drop_last(), mn, mx), s.last(), mn, mx)
    }
}

pub open spec fn flat(ss: Seq<Seq<Response>>) -> Seq<Response>
    decreases ss.len(),
{
    if ss.len() == 0 {
        Seq::empty()
    } else {
        flat(ss.drop_last()) + ss.last()
    }
}

pub open spec fn ispt(b: Seq<Seq<Response>>, a: Seq<Response>) -> bool {
    flat(b) =~= a
}

pub open spec fn cinv(st: CS, asf: Seq<Response>, mn: nat, mx: nat) -> bool {
    &&& forall|k: int|
        #![auto]
        tc(asf, k) < mx ==> (gz(st.sm, k) == sc(asf, k) && gz(st.tm, k) == tc(asf, k))
    &&& forall|k: int| #![auto] tc(asf, k) >= mx ==> (gz(st.sm, k) == 0 && gz(st.tm, k) == 0)
    &&& st.em =~= refq(asf, mn)
}

proof fn l_tc_push(s: Seq<Response>, r: Response, k: int)
    ensures
        tc(s.push(r), k) == tc(s, k) + if r.key == k {
            1nat
        } else {
            0nat
        },
{
    assert(s.push(r).drop_last() =~= s);
}

proof fn l_sc_push(s: Seq<Response>, r: Response, k: int)
    ensures
        sc(s.push(r), k) == sc(s, k) + if r.key == k && r.is_ok {
            1nat
        } else {
            0nat
        },
{
    assert(s.push(r).drop_last() =~= s);
}

proof fn lemma_gz_insert_other(m: Map<int, nat>, key: int, val: nat, other: int)
    requires
        key != other,
    ensures
        gz(m.insert(key, val), other) == gz(m, other),
{
}

proof fn lemma_gz_remove_other(m: Map<int, nat>, key: int, other: int)
    requires
        key != other,
    ensures
        gz(m.remove(key), other) == gz(m, other),
{
}

proof fn li(mn: nat, mx: nat)
    requires
        mn > 0,
        mx > 0,
    ensures
        cinv(cs0(), Seq::empty(), mn, mx),
{
    assert forall|k: int| !(sc(Seq::<Response>::empty(), k) >= mn) by {}
    assert(refq(Seq::<Response>::empty(), mn) =~= Set::<int>::empty());
}

proof fn ls(st: CS, asf: Seq<Response>, r: Response, mn: nat, mx: nat)
    requires
        cinv(st, asf, mn, mx),
        bnd(asf.push(r), mx),
        mn <= mx,
        mn > 0,
        mx > 0,
    ensures
        cinv(cstp(st, r, mn, mx), asf.push(r), mn, mx),
{
    let na = asf.push(r);
    let ns = cstp(st, r, mn, mx);
    assert(na.drop_last() =~= asf);
    let os = gz(st.sm, r.key);
    let ot = gz(st.tm, r.key);
    let nsr = if r.is_ok {
        os + 1
    } else {
        os
    };
    let ntr = ot + 1;
    // For k == r.key: tc(na,r.key) = tc(asf,r.key)+1, sc(na,r.key) = sc(asf,r.key)+(if r.is_ok 1 else 0)
    // For k != r.key: tc(na,k) = tc(asf,k), sc(na,k) = sc(asf,k)
    assert forall|k: int|
        #![auto]
        tc(na, k) < mx ==> (gz(ns.sm, k) == sc(na, k) && gz(ns.tm, k) == tc(na, k)) by {
        if k == r.key {
            // tc(asf,r.key) < mx (since tc(na,r.key)=tc(asf,r.key)+1 and bounded => tc(na,r.key)<=mx)
            // By invariant: ot==tc(asf,r.key), os==sc(asf,r.key) (if tc(asf,r.key)<mx)
            // ntr = ot+1 = tc(asf,r.key)+1 = tc(na,r.key) < mx => insert branch
            // But we also need tc(asf,r.key)<mx. Since tc(na,r.key)<mx and tc(na,r.key)=tc(asf,r.key)+1,
            // tc(asf,r.key) = tc(na,r.key)-1 < mx.
        } else {
            // Maps unchanged for k != r.key. Counts unchanged.
        }
    }
    // Part 2: keys at/above max
    l_tc_push(asf, r, r.key);
    l_sc_push(asf, r, r.key);
    // Pre-compute the r.key case
    assert(tc(na, r.key) == tc(asf, r.key) + 1);
    if tc(na, r.key) >= mx {
        assert(tc(asf, r.key) < mx);
        assert(gz(st.tm, r.key) == tc(asf, r.key));
        assert(gz(ns.sm, r.key) == 0);
        assert(gz(ns.tm, r.key) == 0);
    }
    assert forall|k: int| #![auto] tc(na, k) >= mx ==> (gz(ns.sm, k) == 0 && gz(ns.tm, k) == 0) by {
        l_tc_push(asf, r, k);
        if k != r.key {
            // tc(na,k)==tc(asf,k)>=mx. cstp only modifies maps at r.key.
            lemma_gz_remove_other(st.sm, r.key, k);
            lemma_gz_remove_other(st.tm, r.key, k);
            lemma_gz_insert_other(st.sm, r.key, nsr, k);
            lemma_gz_insert_other(st.tm, r.key, ntr, k);
            // So gz(ns.sm, k) == gz(st.sm, k) and gz(ns.tm, k) == gz(st.tm, k).
            // By invariant (tc(asf,k)>=mx): gz(st.sm,k)==0 and gz(st.tm,k)==0.
        }
        // k == r.key: already proved above

    }
    assert forall|k: int| #[trigger] ns.em.contains(k) == (sc(na, k) >= mn) by {
        if k == r.key {
            // sc(na,r.key) = sc(asf,r.key) + (if r.is_ok 1 else 0)
            // If tc(asf,r.key)<mx: os==sc(asf,r.key). nsr==sc(na,r.key).
            // If tc(asf,r.key)>=mx: impossible (same contradiction as above).
        } else {
            // sc(na,k)=sc(asf,k). em for k unchanged.
        }
    }
    assert(ns.em =~= refq(na, mn));
}

proof fn lr(st: CS, s: Seq<Response>, mn: nat, mx: nat, p: Seq<Response>)
    requires
        cinv(st, p, mn, mx),
        bnd(p + s, mx),
        mn <= mx,
        mn > 0,
        mx > 0,
    ensures
        cinv(crn(st, s, mn, mx), p + s, mn, mx),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(p + s =~= p);
    } else {
        let s0 = s.drop_last();
        let r = s.last();
        assert(p + s =~= (p + s0).push(r));
        assert forall|k: int| tc(p + s0, k) <= mx by {
            l_tc(p + s0, seq![r], k);
            assert((p + s0) + seq![r] =~= p + s);
        }
        lr(st, s0, mn, mx, p);
        assert((p + s0).push(r) =~= p + s);
        ls(crn(st, s0, mn, mx), p + s0, r, mn, mx);
    }
}

pub open spec fn crb(b: Seq<Seq<Response>>, mn: nat, mx: nat) -> CS
    decreases b.len(),
{
    if b.len() == 0 {
        cs0()
    } else {
        crn(crb(b.drop_last(), mn, mx), b.last(), mn, mx)
    }
}

proof fn lb(b: Seq<Seq<Response>>, mn: nat, mx: nat)
    requires
        bnd(flat(b), mx),
        mn <= mx,
        mn > 0,
        mx > 0,
    ensures
        cinv(crb(b, mn, mx), flat(b), mn, mx),
    decreases b.len(),
{
    if b.len() == 0 {
        li(mn, mx);
    } else {
        let p = b.drop_last();
        assert(flat(b) =~= flat(p) + b.last());
        assert forall|k: int| tc(flat(p), k) <= mx by {
            l_tc(flat(p), b.last(), k);
        }
        lb(p, mn, mx);
        lr(crb(p, mn, mx), b.last(), mn, mx, flat(p));
    }
}

pub proof fn determinism_theorem(
    all: Seq<Response>,
    p1: Seq<Seq<Response>>,
    p2: Seq<Seq<Response>>,
    mn: nat,
    mx: nat,
)
    requires
        ispt(p1, all),
        ispt(p2, all),
        bnd(all, mx),
        mn <= mx,
        mn > 0,
        mx > 0,
    ensures
        crb(p1, mn, mx).em =~= crb(p2, mn, mx).em,
        crb(p1, mn, mx).em =~= refq(all, mn),
{
    lb(p1, mn, mx);
    lb(p2, mn, mx);
}

} // verus!
fn main() {}
