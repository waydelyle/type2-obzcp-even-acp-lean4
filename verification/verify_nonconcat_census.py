#!/usr/bin/env python3
"""
Standalone exhaustive enumerator for the N = 3..15 canonical optimal Type-II
OB-ZCP concatenation vs. non-concatenation class census.

Uses lossless tail-AACF bucketing over all 2^N binary words and checks:
  1. Exact canonical optimal class counts (concat, non-concat) for N = 3..15:
     (1, 0), (3, 0), (7, 2), (18, 10), (21, 17), (43, 45), (86, 89).
  2. Exact 0-mismatch equivalence between Lean's `IsSymConcat` predicate and
     membership in the full 64-element AACF concatenation orbit.
"""

from collections import defaultdict
import sys


def int_to_seq(mask: int, n: int):
    return [1 if ((mask >> i) & 1) else -1 for i in range(n)]


def seq_to_int(seq) -> int:
    v = 0
    for i, x in enumerate(seq):
        if x == 1:
            v |= 1 << i
    return v


def neg_mask(mask: int, full: int) -> int:
    return mask ^ full


def rev_mask(mask: int, n: int) -> int:
    out = 0
    for i in range(n):
        if (mask >> i) & 1:
            out |= 1 << (n - 1 - i)
    return out


def canonical_64_mask(a: int, b: int, n: int, rev_tbl, alt_mask: int, full: int):
    best = None
    for alt in (0, alt_mask):
        aa = a ^ alt
        bb = b ^ alt
        for p, q in ((aa, bb), (bb, aa)):
            p_revs = (p, rev_tbl[p])
            q_revs = (q, rev_tbl[q])
            for p1 in p_revs:
                p_negs = (p1, p1 ^ full)
                for q1 in q_revs:
                    q_negs = (q1, q1 ^ full)
                    for p2 in p_negs:
                        for q2 in q_negs:
                            cand = (p2, q2)
                            if best is None or cand < best:
                                best = cand
    return best


def is_sym_concat(a_seq, b_seq, m: int) -> bool:
    """Exact mirror of Lean's `Zcp.IsSymConcat` predicate."""
    n = 2 * m + 1
    assert len(a_seq) == n and len(b_seq) == n
    a_rev = a_seq[::-1]
    b_rev = b_seq[::-1]
    for a1 in (a_seq, a_rev):
        for b1 in (b_seq, b_rev):
            for sgn in (1, -1):
                b2 = [sgn * v for v in b1]
                # Split at m: prefix match and suffix negated
                if a1[:m] == b2[:m] and all(a1[i] == -b2[i] for i in range(m, n)):
                    return True
                # Split at m + 1: prefix match and suffix negated
                if a1[: m + 1] == b2[: m + 1] and all(a1[i] == -b2[i] for i in range(m + 1, n)):
                    return True
    return False


def is_in_64_concat_orbit(a: int, b: int, n: int, m: int, rev_tbl, alt_mask: int, full: int) -> bool:
    """Check whether ANY element of the 64-element AACF orbit is (x||y, x||-y)."""
    low_m = (1 << m) - 1
    high_mp1 = full ^ low_m
    for alt in (0, alt_mask):
        aa = a ^ alt
        bb = b ^ alt
        for p, q in ((aa, bb), (bb, aa)):
            for p1 in (p, rev_tbl[p]):
                for q1 in (q, rev_tbl[q]):
                    for p2 in (p1, p1 ^ full):
                        for q2 in (q1, q1 ^ full):
                            if (p2 & low_m) == (q2 & low_m) and ((p2 ^ q2) & high_mp1) == high_mp1:
                                return True
    return False


def enumerate_n(n: int):
    m = (n - 1) // 2
    full = (1 << n) - 1
    alt_mask = sum(1 << i for i in range(1, n, 2))
    rev_tbl = [rev_mask(x, n) for x in range(1 << n)]

    # Precompute full AACF using popcount: R(u) = (n - u) - 2 * popcount((x ^ (x >> u)) & mask_u)
    masks = [(1 << (n - u)) - 1 for u in range(n)]
    tail_buckets = defaultdict(list)
    head_aacf = [None] * (1 << n)

    for w in range(1 << n):
        # Break global negation on first word only? Keep all words in buckets so negation pairs match
        tail = tuple((n - u) - 2 * ((w ^ (w >> u)) & masks[u]).bit_count() for u in range(m + 1, n))
        tail_buckets[tail].append(w)

    seen = {}
    mismatches = 0
    for tail, words in tail_buckets.items():
        neg_tail = tuple(-v for v in tail)
        if neg_tail not in tail_buckets:
            continue
        if tail > neg_tail:
            continue
        partners = tail_buckets[neg_tail]
        for a in words:
            ha = head_aacf[a]
            if ha is None:
                ha = tuple((n - u) - 2 * ((a ^ (a >> u)) & masks[u]).bit_count() for u in range(1, m + 1))
                head_aacf[a] = ha
            for b in partners:
                hb = head_aacf[b]
                if hb is None:
                    hb = tuple((n - u) - 2 * ((b ^ (b >> u)) & masks[u]).bit_count() for u in range(1, m + 1))
                    head_aacf[b] = hb
                if all(abs(ha[idx] + hb[idx]) == 2 for idx in range(m)):
                    canon = canonical_64_mask(a, b, n, rev_tbl, alt_mask, full)
                    if canon not in seen:
                        orb_concat = is_in_64_concat_orbit(canon[0], canon[1], n, m, rev_tbl, alt_mask, full)
                        lean_concat = is_sym_concat(int_to_seq(canon[0], n), int_to_seq(canon[1], n), m)
                        if orb_concat != lean_concat:
                            mismatches += 1
                        seen[canon] = orb_concat

    c_cnt = sum(1 for v in seen.values() if v)
    nc_cnt = sum(1 for v in seen.values() if not v)
    return c_cnt, nc_cnt, mismatches


def main():
    expected = {
        3: (1, 0),
        5: (3, 0),
        7: (7, 2),
        9: (18, 10),
        11: (21, 17),
        13: (43, 45),
        15: (86, 89),
    }
    for n, exp in expected.items():
        c_cnt, nc_cnt, mm = enumerate_n(n)
        assert (c_cnt, nc_cnt) == exp, f"N={n}: got {(c_cnt, nc_cnt)}, expected {exp}"
        assert mm == 0, f"N={n}: {mm} mismatches between IsSymConcat and 64-orbit"
        print(f"  N = {n:2d}: concat = {c_cnt:2d}, non-concat = {nc_cnt:2d}, total = {c_cnt + nc_cnt:3d} (0 IsSymConcat mismatches)")
    print("[PASS] Exhaustive N = 3..15 non-concatenation census verified 7/7 exact.")


if __name__ == "__main__":
    main()
