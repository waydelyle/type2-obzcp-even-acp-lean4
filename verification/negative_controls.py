#!/usr/bin/env python3
"""
Hostile negative control test suite (>= 12 controls) confirming that the
standalone verifier strictly rejects invalid, suboptimal, corrupted, and
symmetry-duplicate pairs across OB-ZCP, uneven seed, gap-2, and even-ACP modes.
"""

import json
import pathlib
import sys

from verify_all import (
    alt_seq,
    canonical_64,
    neg_seq,
    parse_seq,
    rev_seq,
    verify_even_acp,
    verify_gap2,
    verify_optimal_obzcp,
    verify_uneven_seed,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA_DIR = REPO_ROOT / "data"


def expect_reject(name: str, ok: bool, detail: str):
    if ok:
        raise AssertionError(f"CONTROL FAILED (unexpectedly accepted): {name}")
    print(f"  [REJECTED AS EXPECTED] {name}: {detail}")


def main():
    new7 = {
        w["n"]: (parse_seq(w["A"]), parse_seq(w["B"]))
        for w in (
            json.loads(l)
            for l in (DATA_DIR / "new_7_open_witnesses.jsonl").read_text(encoding="utf-8").splitlines()
            if l.strip()
        )
    }
    acps = {
        r["M"]: (parse_seq(r["P"]), parse_seq(r["Q"]))
        for r in (
            json.loads(l)
            for l in (DATA_DIR / "even_acp_48_56.jsonl").read_text(encoding="utf-8").splitlines()
            if l.strip()
        )
    }

    print("Running 12 hostile negative controls...")

    # NC1: Single-bit flip in N = 67
    a67, b67 = list(new7[67][0]), list(new7[67][1])
    a67[10] *= -1
    ok, msg = verify_optimal_obzcp(a67, b67)
    expect_reject("NC01_single_bit_flip_N67", ok, msg)

    # NC2: Cyclic shift of A in N = 69
    a69, b69 = new7[69]
    ok, msg = verify_optimal_obzcp(a69[1:] + a69[:1], b69)
    expect_reject("NC02_cyclic_shift_N69", ok, msg)

    # NC3: Wrong even length (truncate N = 67 to N = 66)
    ok, msg = verify_optimal_obzcp(new7[67][0][:-1], new7[67][1][:-1])
    expect_reject("NC03_even_length_N66", ok, msg)

    # NC4: Suboptimal Z-optimal pair with sidelobe 6 (endpoint 2+1 cut on Golay G = 16 -> N = 29)
    # Build G = 16 Golay pair by standard Golay doubling from (++, +-)
    g_a, g_b = [1, 1], [1, -1]
    for _ in range(3):
        g_a, g_b = g_a + g_b, g_a + neg_seq(g_b)
    a29_sub = g_a[2:] + g_b[1:]
    b29_sub = g_a[2:] + neg_seq(g_b[1:])
    ok, msg = verify_optimal_obzcp(a29_sub, b29_sub)
    expect_reject("NC04_suboptimal_sidelobe_6_N29", ok, msg)

    # NC5: 64-element symmetry-group duplicate detection on N = 73
    a73, b73 = new7[73]
    a73_dup = alt_seq(rev_seq(b73))
    b73_dup = neg_seq(alt_seq(a73))
    is_new_class = canonical_64(a73, b73) != canonical_64(a73_dup, b73_dup)
    expect_reject("NC05_duplicate_64sym_N73", is_new_class, "identical 64-group canonical representative")

    # NC6: Corrupted even ACP mid-lag (flip P48[0])
    p48, q48 = list(acps[48][0]), list(acps[48][1])
    p48[0] *= -1
    ok, msg = verify_even_acp(p48, q48, expected_d=24, expected_val=2)
    expect_reject("NC06_corrupted_even_acp_midlag_M48", ok, msg)

    # NC7: Nonzero side-lag in even ACP (flip P48[10])
    p48b, q48b = list(acps[48][0]), list(acps[48][1])
    p48b[10] *= -1
    ok, msg = verify_even_acp(p48b, q48b, expected_d=24, expected_val=2)
    expect_reject("NC07_nonzero_sidelag_even_acp_M48", ok, msg)

    # NC8: Corrupted Turyn gap-2 seed (flip gap2_23 x[5])
    x23 = acps[48][0][:23]
    y25 = acps[48][0][23:]
    x23_bad = list(x23)
    x23_bad[5] *= -1
    ok, msg = verify_gap2(x23_bad, y25)
    expect_reject("NC08_corrupted_gap2_seed_m23", ok, msg)

    # NC9: Non-binary entry 0 in sequence
    a67_z = list(new7[67][0])
    a67_z[0] = 0
    ok, msg = verify_optimal_obzcp(a67_z, new7[67][1])
    expect_reject("NC09_non_binary_entry_0", ok, msg)

    # NC10: Unnegated concatenation (x || y, x || y) breaks ZCZ
    x33 = new7[67][0][:33]
    y34 = new7[67][0][33:]
    ok, msg = verify_optimal_obzcp(x33 + y34, x33 + y34)
    expect_reject("NC10_unnegated_concat_ZCZ_broken", ok, msg)

    # NC11: Wrong appended sign in single-defect extension (M = 48 needs s = -1, try s = +1)
    ok, msg = verify_uneven_seed(acps[48][0], acps[48][1] + [1])
    expect_reject("NC11_wrong_sign_single_defect_ext_M48", ok, msg)

    # NC12: Wrong defect sign expectation on M = 56 (actual C(28) = +2, expect -2)
    ok, msg = verify_even_acp(acps[56][0], acps[56][1], expected_d=28, expected_val=-2)
    expect_reject("NC12_wrong_defect_sign_M56", ok, msg)

    print("[PASS] 12/12 hostile negative controls rejected.")


if __name__ == "__main__":
    main()
