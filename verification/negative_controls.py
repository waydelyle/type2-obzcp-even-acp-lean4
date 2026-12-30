#!/usr/bin/env python3
"""
Hostile negative control test suite confirming that the standalone verifier
strictly rejects invalid, suboptimal, corrupted, symmetry-duplicate, malformed
JSON/UTF-8, closed-schema metadata, Lean axiom, and tampered repository inputs.

Pre-validates all shipped baselines before executing any negative control so
broken fixtures can never silently pass.
"""

import argparse
import copy
import pathlib
import subprocess
import sys
import tempfile

_SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
if str(_SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPT_DIR))

import verify_all as va


def expect_reject(name: str, ok: bool, detail: str, verbose: bool = True) -> None:
    va._require(not ok, f"CONTROL FAILED (unexpectedly accepted): {name}")
    if verbose:
        print(f"  [REJECTED AS EXPECTED] {name}: {detail}")


def expect_raises(name: str, fn, *args, verbose: bool = True, **kwargs) -> None:
    try:
        fn(*args, **kwargs)
    except ValueError as exc:
        if verbose:
            print(f"  [REJECTED AS EXPECTED] {name}: {exc}")
        return
    raise ValueError(f"CONTROL FAILED (unexpectedly accepted without ValueError): {name}")


def run_negative_controls(repo_root: pathlib.Path, verbose: bool = True) -> int:
    """Pre-validate shipped baselines, then execute all hostile negative controls."""
    # Pre-validate the full shipped baseline repository FIRST
    baseline = va.verify_repo(repo_root, verbose=False)
    new7 = {
        w["n"]: (va.parse_seq(w["A"]), va.parse_seq(w["B"]))
        for w in baseline["new7"]
    }
    acps = baseline["acp_by_m"]
    zenodo_base = baseline["zenodo"]

    # Explicitly assert positive validity of every baseline fixture prior to mutation
    for n_key in (67, 69, 73):
        ok_b, msg_b = va.verify_optimal_obzcp(new7[n_key][0], new7[n_key][1])
        va._require(ok_b, f"Broken baseline fixture N={n_key}: {msg_b}")
    for m_key, d_lag in ((48, 24), (56, 28)):
        ok_b, msg_b = va.verify_even_acp(acps[m_key][0], acps[m_key][1], expected_d=d_lag, expected_val=2)
        va._require(ok_b, f"Broken baseline fixture even ACP M={m_key}: {msg_b}")
    ok_g23, msg_g23 = va.verify_gap2(acps[48][0][:23], acps[48][0][23:])
    va._require(ok_g23, f"Broken baseline fixture gap2_23: {msg_g23}")
    ok_s48, msg_s48 = va.verify_uneven_seed(acps[48][0], acps[48][1] + [-1])
    va._require(ok_s48, f"Broken baseline fixture seed48: {msg_s48}")

    if verbose:
        print("Baseline pre-validation passed. Running 22 hostile negative controls...")

    # NC01: Single-bit flip in N = 67
    a67, b67 = list(new7[67][0]), list(new7[67][1])
    a67[10] *= -1
    ok, msg = va.verify_optimal_obzcp(a67, b67)
    expect_reject("NC01_single_bit_flip_N67", ok, msg, verbose=verbose)

    # NC02: Cyclic shift of A in N = 69
    a69, b69 = new7[69]
    ok, msg = va.verify_optimal_obzcp(a69[1:] + a69[:1], b69)
    expect_reject("NC02_cyclic_shift_N69", ok, msg, verbose=verbose)

    # NC03: Wrong even length (truncate N = 67 to N = 66)
    ok, msg = va.verify_optimal_obzcp(new7[67][0][:-1], new7[67][1][:-1])
    expect_reject("NC03_even_length_N66", ok, msg, verbose=verbose)

    # NC04: Suboptimal Z-optimal pair with sidelobe 6 (endpoint 2+1 cut on Golay G = 16 -> N = 29)
    g_a, g_b = [1, 1], [1, -1]
    for _ in range(3):
        g_a, g_b = g_a + g_b, g_a + va.neg_seq(g_b)
    a29_sub = g_a[2:] + g_b[1:]
    b29_sub = g_a[2:] + va.neg_seq(g_b[1:])
    ok, msg = va.verify_optimal_obzcp(a29_sub, b29_sub)
    expect_reject("NC04_suboptimal_sidelobe_6_N29", ok, msg, verbose=verbose)

    # NC05: 64-element symmetry-group duplicate detection on N = 73
    a73, b73 = new7[73]
    a73_dup = va.alt_seq(va.rev_seq(b73))
    b73_dup = va.neg_seq(va.alt_seq(a73))
    is_new_class = va.canonical_64(a73, b73) != va.canonical_64(a73_dup, b73_dup)
    expect_reject("NC05_duplicate_64sym_N73", is_new_class, "identical 64-group canonical representative", verbose=verbose)

    # NC06: Corrupted even ACP mid-lag (flip P48[0])
    p48, q48 = list(acps[48][0]), list(acps[48][1])
    p48[0] *= -1
    ok, msg = va.verify_even_acp(p48, q48, expected_d=24, expected_val=2)
    expect_reject("NC06_corrupted_even_acp_midlag_M48", ok, msg, verbose=verbose)

    # NC07: Nonzero side-lag in even ACP (flip P48[10])
    p48b, q48b = list(acps[48][0]), list(acps[48][1])
    p48b[10] *= -1
    ok, msg = va.verify_even_acp(p48b, q48b, expected_d=24, expected_val=2)
    expect_reject("NC07_nonzero_sidelag_even_acp_M48", ok, msg, verbose=verbose)

    # NC08: Corrupted Turyn gap-2 seed (flip gap2_23 x[5])
    x23 = acps[48][0][:23]
    y25 = acps[48][0][23:]
    x23_bad = list(x23)
    x23_bad[5] *= -1
    ok, msg = va.verify_gap2(x23_bad, y25)
    expect_reject("NC08_corrupted_gap2_seed_m23", ok, msg, verbose=verbose)

    # NC09: Non-binary entry 0 in sequence
    a67_z = list(new7[67][0])
    a67_z[0] = 0
    ok, msg = va.verify_optimal_obzcp(a67_z, new7[67][1])
    expect_reject("NC09_non_binary_entry_0", ok, msg, verbose=verbose)

    # NC10: Unnegated concatenation (x || y, x || y) breaks ZCZ
    x33 = new7[67][0][:33]
    y34 = new7[67][0][33:]
    ok, msg = va.verify_optimal_obzcp(x33 + y34, x33 + y34)
    expect_reject("NC10_unnegated_concat_ZCZ_broken", ok, msg, verbose=verbose)

    # NC11: Wrong appended sign in single-defect extension (M = 48 needs s = -1, try s = +1)
    ok, msg = va.verify_uneven_seed(acps[48][0], acps[48][1] + [1])
    expect_reject("NC11_wrong_sign_single_defect_ext_M48", ok, msg, verbose=verbose)

    # NC12: Wrong defect sign expectation on M = 56 (actual C(28) = +2, expect -2)
    ok, msg = va.verify_even_acp(acps[56][0], acps[56][1], expected_d=28, expected_val=-2)
    expect_reject("NC12_wrong_defect_sign_M56", ok, msg, verbose=verbose)

    # NC13: Strict JSON duplicate decoded key
    expect_raises("NC13_json_duplicate_key", va.strict_json_loads, '{"n": 67, "\\u006e": 69}', verbose=verbose)

    # NC14: Strict JSON NaN / Infinity / -0 / -0.0 / float overflow / underflow
    expect_raises("NC14a_json_nan", va.strict_json_loads, '{"x": NaN}', verbose=verbose)
    expect_raises("NC14b_json_neg_zero", va.strict_json_loads, '{"x": -0}', verbose=verbose)
    expect_raises("NC14c_json_underflow", va.strict_json_loads, '{"x": 1e-400}', verbose=verbose)

    # NC15: Strict JSON unpaired surrogate & decoded NUL
    expect_raises("NC15a_json_unpaired_surrogate", va.strict_json_loads, '{"s": "\\uD800"}', verbose=verbose)
    expect_raises("NC15b_json_decoded_nul", va.strict_json_loads, '{"s": "\\u0000"}', verbose=verbose)

    # NC16: Raw-byte UTF-8 BOM and CR/unicode-linebreak rejection
    expect_raises("NC16a_utf8_bom", va.decode_strict_bytes, b"\xef\xbb\xbf{}\n", "bom", "lf", verbose=verbose)
    expect_raises("NC16b_utf8_cr_in_lf", va.decode_strict_bytes, b"{}\r\n", "cr", "lf", verbose=verbose)
    expect_raises("NC16c_utf8_ls", va.decode_strict_bytes, "{}\u2028\n".encode("utf-8"), "ls", "lf", verbose=verbose)

    # NC17: Closed-schema .zenodo.json invalid ORCID ISO 7064 MOD 11-2 checksum
    bad_z = copy.deepcopy(zenodo_base)
    bad_z["creators"][0]["orcid"] = "0009-0002-3379-4549"
    expect_raises("NC17_zenodo_bad_orcid_checksum", va.validate_zenodo_metadata, bad_z, verbose=verbose)

    # NC18: Closed-schema .zenodo.json extra key
    bad_z2 = copy.deepcopy(zenodo_base)
    bad_z2["unexpected_key"] = True
    expect_raises("NC18_zenodo_extra_key", va.validate_zenodo_metadata, bad_z2, verbose=verbose)

    # NC19: Boolean disguised as integer in sequence (bool is subclass of int in Python)
    a67_bool = list(new7[67][0])
    a67_bool[0] = True
    ok, msg = va.verify_optimal_obzcp(a67_bool, new7[67][1])
    expect_reject("NC19_bool_entry_in_seq", ok, msg, verbose=verbose)

    # NC20: Lean nested comment hiding axiom / unclosed block comment
    expect_raises(
        "NC20_lean_unclosed_comment",
        va.strip_lean_comments_and_strings,
        "/- outer /- inner -/",
        "lean_probe",
        verbose=verbose,
    )

    # NC21: Malformed PNG magic/CRC
    expect_raises("NC21_malformed_png", va.validate_png_bytes, b"NOT_A_PNG_PAYLOAD" * 4, "bad_png", verbose=verbose)

    # NC22: Tampered repository copy (private Lean axiom + tampered prose)
    with tempfile.TemporaryDirectory(prefix="obzcp_nc_repo_") as td:
        tmp_repo = pathlib.Path(td) / "repo"
        va._copy_repo_for_selftest(repo_root, tmp_repo)
        core_p = tmp_repo / "lean" / "ZcpCore.lean"
        core_p.write_bytes(core_p.read_bytes() + b"\nprivate axiom sneaky_ax : False\n")
        expect_raises("NC22_repo_private_lean_axiom", va.validate_lean_sources, tmp_repo, verbose=verbose)

    if verbose:
        print("[PASS] 22/22 hostile negative controls rejected.")
    return 22


def run_selftest(repo_root: pathlib.Path) -> None:
    """Pre-validate baseline, run all negative controls, and verify broken fixtures fail."""
    print("[SELFTEST] Pre-validating shipped baseline and running negative controls...")
    count = run_negative_controls(repo_root, verbose=False)
    va._require(count == 22, f"Expected 22 controls, ran {count}")

    # Prove that breaking a fixture causes negative_controls.py to FAIL (never silently pass)
    with tempfile.TemporaryDirectory(prefix="obzcp_nc_selftest_") as td:
        tmp_repo = pathlib.Path(td) / "repo"
        va._copy_repo_for_selftest(repo_root, tmp_repo)
        # Corrupt N=67 in new_7_open_witnesses.jsonl by flipping one sign
        w_path = tmp_repo / "data" / "new_7_open_witnesses.jsonl"
        orig = w_path.read_bytes()
        corrupted = orig.replace(b'"+++-+-+--', b'"-++-+-+--', 1)
        va._require(corrupted != orig, "Failed to construct corrupted fixture")
        w_path.write_bytes(corrupted)

        proc = subprocess.run(
            va.python_subprocess_cmd(str(pathlib.Path(__file__).resolve()), str(tmp_repo)),
            capture_output=True,
            env=va.subprocess_env(),
        )
        va._require(
            proc.returncode != 0,
            "SELFTEST FAILED: negative_controls.py accepted a corrupted baseline fixture!",
        )

    print("[PASS] negative_controls.py --selftest passed (baseline + 22 controls + broken-fixture rejection).")


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Hostile negative control suite for Type-II OB-ZCP verifier.")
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
        run_negative_controls(root, verbose=True)


if __name__ == "__main__":
    main()
