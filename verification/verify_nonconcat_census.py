#!/usr/bin/env python3
"""
Standalone exhaustive enumerator for the N = 3..15 canonical optimal Type-II
OB-ZCP concatenation vs. non-concatenation class census.

Uses lossless tail-AACF bucketing over all 2^N binary words and checks:
  1. Exact canonical optimal class counts (concat, non-concat) for N = 3..15:
     (1, 0), (3, 0), (7, 2), (18, 10), (21, 17), (43, 45), (86, 89).
  2. Exact 0-mismatch equivalence between Lean's `IsSymConcat` predicate and
     membership in the full 64-element AACF concatenation orbit.
  3. Cross-verification of the concrete Lean non-concatenation certificates
     at N = 7, 9, 15, 17 from lean/ZcpWitnesses.lean.
"""

import argparse
from collections import defaultdict
import pathlib
import subprocess
import sys

_SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
if str(_SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPT_DIR))

import verify_all as va

EXPECTED_CENSUS = {
    3: (1, 0),
    5: (3, 0),
    7: (7, 2),
    9: (18, 10),
    11: (21, 17),
    13: (43, 45),
    15: (86, 89),
}


def int_to_seq(mask: int, n: int) -> list[int]:
    va._require(type(mask) is int and mask >= 0, f"Invalid mask: {mask!r}")
    va._require(type(n) is int and n >= 1, f"Invalid length n: {n!r}")
    return [1 if ((mask >> i) & 1) else -1 for i in range(n)]


def seq_to_int(seq) -> int:
    va._require(all(type(x) is int and x in (-1, 1) for x in seq), "Non-binary entry in seq_to_int")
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
    va._require(type(m) is int and m >= 1, f"Invalid half-length m={m!r}")
    n = 2 * m + 1
    va._require(len(a_seq) == n and len(b_seq) == n, f"Expected lengths ({n}, {n}), got ({len(a_seq)}, {len(b_seq)})")
    va._require(
        all(type(v) is int and v in (-1, 1) for v in a_seq)
        and all(type(v) is int and v in (-1, 1) for v in b_seq),
        "Non-binary entry in is_sym_concat",
    )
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


def _interleave(u: list[int], v: list[int]) -> list[int]:
    va._require(len(u) == len(v), "Interleave length mismatch")
    out: list[int] = []
    for x, y in zip(u, v):
        out.append(x)
        out.append(y)
    return out


def verify_lean_nonconcat_certificates(repo_root: pathlib.Path) -> None:
    """Cross-verify Lean's concrete N = 7, 9, 15, 17 non-concatenation certificates."""
    ldefs = va.validate_lean_sources(repo_root)
    g2_a, g2_b = ldefs["g2_a"], ldefs["g2_b"]
    g4_a, g4_b = ldefs["g4_a"], ldefs["g4_b"]

    cases = [
        (
            "nonconcat_N7",
            7,
            _interleave(g2_a[:-1], g2_a[:-1]) + [g2_a[-1]] + _interleave(g2_b, va.neg_seq(g2_b)),
            _interleave(g2_a[:-1], va.neg_seq(g2_a[:-1])) + [g2_a[-1]] + _interleave(g2_b, g2_b),
        ),
        (
            "nonconcat_N9",
            9,
            _interleave(g2_a, g2_a) + [1] + _interleave(g2_b, va.neg_seq(g2_b)),
            _interleave(g2_a, va.neg_seq(g2_a)) + [1] + _interleave(g2_b, g2_b),
        ),
        (
            "nonconcat_N15",
            15,
            _interleave(g4_a[:-1], g4_a[:-1]) + [g4_a[-1]] + _interleave(g4_b, va.neg_seq(g4_b)),
            _interleave(g4_a[:-1], va.neg_seq(g4_a[:-1])) + [g4_a[-1]] + _interleave(g4_b, g4_b),
        ),
        (
            "nonconcat_N17",
            17,
            _interleave(g4_a, g4_a) + [1] + _interleave(g4_b, va.neg_seq(g4_b)),
            _interleave(g4_a, va.neg_seq(g4_a)) + [1] + _interleave(g4_b, g4_b),
        ),
    ]
    for name, exp_n, a_seq, b_seq in cases:
        va._require(len(a_seq) == exp_n and len(b_seq) == exp_n, f"{name}: wrong length")
        ok, msg = va.verify_optimal_obzcp(a_seq, b_seq)
        va._require(ok, f"{name}: not optimal OB-ZCP: {msg}")
        m = (exp_n - 1) // 2
        va._require(not is_sym_concat(a_seq, b_seq, m), f"{name}: unexpectedly satisfied IsSymConcat")


def enumerate_n(n: int) -> tuple[int, int, int]:
    va._require(type(n) is int and n >= 3 and n % 2 == 1, f"n must be an odd integer >= 3, got {n!r}")
    m = (n - 1) // 2
    full = (1 << n) - 1
    alt_mask = sum(1 << i for i in range(1, n, 2))
    rev_tbl = [rev_mask(x, n) for x in range(1 << n)]

    masks = [(1 << (n - u)) - 1 for u in range(n)]
    tail_buckets = defaultdict(list)
    head_aacf = [None] * (1 << n)

    for w in range(1 << n):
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


def verify_census_result(n: int, got: tuple[int, int, int], expected: tuple[int, int]) -> None:
    c_cnt, nc_cnt, mm = got
    va._require((c_cnt, nc_cnt) == expected, f"N={n}: got {(c_cnt, nc_cnt)}, expected {expected}")
    va._require(mm == 0, f"N={n}: {mm} mismatches between IsSymConcat and 64-orbit")


def run_census(repo_root: pathlib.Path, verbose: bool = True) -> dict[int, tuple[int, int]]:
    va.verify_repo(repo_root, verbose=False)
    verify_lean_nonconcat_certificates(repo_root)

    results = {}
    for n, exp in EXPECTED_CENSUS.items():
        got = enumerate_n(n)
        verify_census_result(n, got, exp)
        c_cnt, nc_cnt, _ = got
        results[n] = (c_cnt, nc_cnt)
        if verbose:
            print(
                f"  N = {n:2d}: concat = {c_cnt:2d}, non-concat = {nc_cnt:2d}, "
                f"total = {c_cnt + nc_cnt:3d} (0 IsSymConcat mismatches)"
            )
    if verbose:
        print("[PASS] Exhaustive N = 3..15 non-concatenation census verified 7/7 exact (+ Lean N = 7, 9, 15, 17 certs).")
    return results


def _expect_raises(label: str, fn, *args, **kwargs) -> None:
    try:
        fn(*args, **kwargs)
    except ValueError:
        return
    raise ValueError(f"SELFTEST FAILED (expected ValueError): {label}")


def run_selftest(repo_root: pathlib.Path) -> None:
    """Pre-validate shipped baseline and N = 3..15 census, then run hostile negative controls."""
    print("[SELFTEST] Pre-validating shipped baseline and N = 3..15 census...")
    results = run_census(repo_root, verbose=False)
    va._require(results == EXPECTED_CENSUS, "Baseline census mismatch")

    # Hostile negative controls on census validators & helpers
    _expect_raises("bad_even_n", enumerate_n, 4)
    _expect_raises("bad_small_n", enumerate_n, 1)
    _expect_raises("bad_count_check", verify_census_result, 7, (7, 3, 0), (7, 2))
    _expect_raises("nonzero_mismatch_check", verify_census_result, 7, (7, 2, 1), (7, 2))
    _expect_raises("is_sym_concat_wrong_len", is_sym_concat, [1, 1, 1], [1, -1], 1)
    _expect_raises("is_sym_concat_non_binary", is_sym_concat, [1, 0, 1], [1, -1, 1], 1)
    _expect_raises("seq_to_int_bool", seq_to_int, [True, 1, -1])

    # Confirm known concatenation pair at N=3 is accepted by is_sym_concat, while N=7 non-concat is rejected
    va._require(is_sym_concat([1, 1, 1], [1, -1, -1], 1), "Known N=3 concat pair failed is_sym_concat")

    # Subprocess flag propagation check on repo root
    proc = subprocess.run(
        va.python_subprocess_cmd(str(pathlib.Path(__file__).resolve()), str(repo_root)),
        capture_output=True,
        env=va.subprocess_env(),
    )
    va._require(proc.returncode == 0, f"Subprocess verify_nonconcat_census failed: {proc.stderr!r}")

    print("[PASS] verify_nonconcat_census.py --selftest passed (baseline + hostile controls).")


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Exhaustive N = 3..15 non-concatenation census verifier.")
    parser.add_argument("repo_pos", nargs="?", default=None, help="Optional repository root path.")
    parser.add_argument("--repo-root", dest="repo_opt", default=None, help="Repository root path.")
    parser.add_argument("--selftest", action="store_true", help="Pre-validate baseline and run hostile self-tests.")
    args = parser.parse_args(argv)
    va._require(
        not (args.repo_pos is not None and args.repo_opt is not None),
        "Specify either positional repo_root or --repo-root, not both",
    )
    return args


def main(argv: list[str] | None = None) -> None:
    args = parse_args(argv)
    root = va.resolve_repo_root(args.repo_pos if args.repo_pos is not None else args.repo_opt)
    if args.selftest:
        run_selftest(root)
    else:
        run_census(root, verbose=True)


if __name__ == "__main__":
    main()
