#!/usr/bin/env python3
"""
Standalone zero-dependency integer verifier for:
  1. All 43 master optimal Type-II OB-ZCPs (data/all_witnesses_3_to_113.jsonl)
  2. All 7 newly constructed optimal Type-II OB-ZCPs and seeds
     (data/new_7_open_witnesses.jsonl, data/new_7_open_seeds.jsonl)
  3. Full template exclusion audit (2G +/- 1, G +/- 1, G - 3, G + 3, 2G + 3, 2^m + 3, 2^m + 7)
  4. All 2 headline KLT Q4.6 even ACPs (data/even_acp_48_56.jsonl: M = 48, 56)
     plus all 6 smaller bridge even ACPs (M = 8, 12, 16, 20, 24, 28)
  5. Bit-for-bit alignment with lean/ZcpWitnesses.lean (N = 55..61, 67..113; M = 48, 56)
"""

import json
import pathlib
import re
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA_DIR = REPO_ROOT / "data"
LEAN_WITNESSES = REPO_ROOT / "lean" / "ZcpWitnesses.lean"


def parse_seq(s: str):
    if not s or any(c not in "+-" for c in s):
        raise ValueError(f"Non-binary sequence string: {s!r}")
    return [1 if c == "+" else -1 for c in s]


def fmt_seq(seq) -> str:
    return "".join("+" if x == 1 else "-" for x in seq)


def neg_seq(seq):
    return [-x for x in seq]


def rev_seq(seq):
    return list(reversed(seq))


def alt_seq(seq):
    return [x if (i % 2 == 0) else -x for i, x in enumerate(seq)]


def aacf(seq, u: int) -> int:
    return sum(seq[i] * seq[i + u] for i in range(len(seq) - u))


def aacf_sum(a, b):
    n = len(a)
    if len(b) != n:
        raise ValueError("Mismatched sequence lengths")
    return [aacf(a, u) + aacf(b, u) for u in range(n)]


def canonical_64(a, b):
    """Canonical representative under the full 64-element AACF symmetry group."""
    best = None
    for alt in (False, True):
        aa = alt_seq(a) if alt else list(a)
        bb = alt_seq(b) if alt else list(b)
        for sw in (False, True):
            p, q = (bb, aa) if sw else (aa, bb)
            for ra in (False, True):
                p1 = rev_seq(p) if ra else p
                for rb in (False, True):
                    q1 = rev_seq(q) if rb else q
                    for na in (False, True):
                        p2 = neg_seq(p1) if na else p1
                        for nb in (False, True):
                            q2 = neg_seq(q1) if nb else q1
                            cand = (tuple(p2), tuple(q2))
                            if best is None or cand < best:
                                best = cand
    return best


def verify_optimal_obzcp(a, b):
    n = len(a)
    if n != len(b) or n < 3 or n % 2 == 0:
        return False, f"Invalid odd equal length: ({len(a)}, {len(b)})"
    if any(x not in (-1, 1) for x in a) or any(x not in (-1, 1) for x in b):
        return False, "Non-binary entry"
    m = (n - 1) // 2
    cs = aacf_sum(a, b)
    if cs[0] != 2 * n:
        return False, f"C(0)={cs[0]} != {2*n}"
    for u in range(1, m + 1):
        if abs(cs[u]) != 2:
            return False, f"Out-of-zone lag u={u}: C(u)={cs[u]} not in {{-2, +2}}"
    for u in range(m + 1, n):
        if cs[u] != 0:
            return False, f"ZCZ violation at u={u}: C(u)={cs[u]} != 0"
    return True, "OK"


def verify_uneven_seed(x, y):
    m = len(x)
    if m < 1 or len(y) != m + 1:
        return False, f"Invalid seed lengths: ({len(x)}, {len(y)})"
    if any(v not in (-1, 1) for v in x) or any(v not in (-1, 1) for v in y):
        return False, "Non-binary seed entry"
    for u in range(1, m + 1):
        val = aacf(x, u) + aacf(y, u)
        if abs(val) != 1:
            return False, f"Seed lag u={u}: R_x(u)+R_y(u)={val} not in {{-1, +1}}"
    return True, "OK"


def verify_even_acp(p, q, expected_d=None, expected_val=None):
    M = len(p)
    if M != len(q) or M < 2 or M % 2 != 0:
        return False, f"Invalid even equal length: ({len(p)}, {len(q)})"
    if any(v not in (-1, 1) for v in p) or any(v not in (-1, 1) for v in q):
        return False, "Non-binary entry"
    cs = aacf_sum(p, q)
    if cs[0] != 2 * M:
        return False, f"C(0)={cs[0]} != {2*M}"
    nz = [(u, cs[u]) for u in range(1, M) if cs[u] != 0]
    if len(nz) != 1:
        return False, f"Expected exactly 1 nonzero lag, found {len(nz)}: {nz[:5]}"
    d, val = nz[0]
    if abs(val) != 2:
        return False, f"Defect magnitude |C({d})|={abs(val)} != 2"
    if expected_d is not None and d != expected_d:
        return False, f"Defect lag {d} != expected {expected_d}"
    if expected_val is not None and val != expected_val:
        return False, f"Defect value {val} != expected {expected_val}"
    return True, f"d={d}, C(d)={val:+d}"


def verify_gap2(x, y):
    m = len(x)
    if m < 1 or len(y) != m + 2:
        return False, f"Invalid gap-2 lengths: ({len(x)}, {len(y)})"
    if any(v not in (-1, 1) for v in x) or any(v not in (-1, 1) for v in y):
        return False, "Non-binary entry"
    for u in range(1, m + 1):
        val = aacf(x, u) + aacf(y, u)
        if val != 0:
            return False, f"Gap-2 lag u={u}: sum={val} != 0"
    return True, "OK"


def parse_lean_list_defs(path: pathlib.Path):
    text = path.read_text(encoding="utf-8")
    defs = {}
    pat = re.compile(r"def\s+([A-Za-z0-9_]+)\s*:\s*List\s+Int\s*:=\s*\[([^\]]+)\]", re.S)
    for m in pat.finditer(text):
        name = m.group(1)
        vals = [int(tok.strip()) for tok in m.group(2).split(",") if tok.strip()]
        defs[name] = vals
    return defs


def golay_numbers(limit: int):
    gs = set()
    a = 1
    while a <= limit:
        b = a
        while b <= limit:
            c = b
            while c <= limit:
                gs.add(c)
                c *= 26
            b *= 10
        a *= 2
    return sorted(gs)


def main():
    # 1. Master 43 OB-ZCPs
    master_rows = [
        json.loads(l)
        for l in (DATA_DIR / "all_witnesses_3_to_113.jsonl").read_text(encoding="utf-8").splitlines()
        if l.strip()
    ]
    assert len(master_rows) == 43, f"Expected 43 master witnesses, got {len(master_rows)}"

    seen_canon = set()
    by_n = {}
    for row in master_rows:
        n = row["n"]
        z = row["Z"]
        a = parse_seq(row["A"])
        b = parse_seq(row["B"])
        assert len(a) == n and len(b) == n and z == (n + 1) // 2
        ok, msg = verify_optimal_obzcp(a, b)
        assert ok, f"Master N={n} failed: {msg}"
        canon = canonical_64(a, b)
        assert canon not in seen_canon, f"Duplicate canonical class at N={n}"
        seen_canon.add(canon)
        by_n[n] = (a, b)

    continuous_expected = list(range(3, 70, 2))
    assert all(n in by_n for n in continuous_expected), "Continuous run N=3..69 broken"
    missing = [n for n in range(3, 114, 2) if n not in by_n]
    assert missing == [71, 75, 77, 83, 85, 87, 89, 91, 93, 99, 101, 107, 109], f"Unexpected missing: {missing}"
    print(f"[PASS] Master OB-ZCPs: {len(master_rows)}/43 verified, 0 canonical duplicates, continuous run N=3..69, 13 missing <= 113.")

    # 2. Seven new open OB-ZCPs & seeds
    new7 = [
        json.loads(l)
        for l in (DATA_DIR / "new_7_open_witnesses.jsonl").read_text(encoding="utf-8").splitlines()
        if l.strip()
    ]
    seeds7 = [
        json.loads(l)
        for l in (DATA_DIR / "new_7_open_seeds.jsonl").read_text(encoding="utf-8").splitlines()
        if l.strip()
    ]
    assert [w["n"] for w in new7] == [67, 69, 73, 95, 97, 111, 113]
    assert len(seeds7) == 7

    for w, s in zip(new7, seeds7):
        n = w["n"]
        m = s["m"]
        assert n == 2 * m + 1
        x = parse_seq(s["x"])
        y = parse_seq(s["y"])
        ok_s, msg_s = verify_uneven_seed(x, y)
        assert ok_s, f"Seed m={m} failed: {msg_s}"
        a_cat = x + y
        b_cat = x + neg_seq(y)
        a_w = parse_seq(w["A"])
        b_w = parse_seq(w["B"])
        assert a_cat == a_w and b_cat == b_w, f"Concatenation mismatch at N={n}"
        assert by_n[n] == (a_w, b_w), f"Master mismatch at N={n}"
        ok_w, msg_w = verify_optimal_obzcp(a_w, b_w)
        assert ok_w, f"New witness N={n} failed: {msg_w}"
    print("[PASS] New open OB-ZCPs: 7/7 verified (N = 67, 69, 73, 95, 97, 111, 113), 7/7 seeds match verbatim.")

    # 3. Template audit across ALL published templates
    gs = golay_numbers(500)
    two_g_pm1 = {2 * g - 1 for g in gs} | {2 * g + 1 for g in gs}
    g_pm1 = {g - 1 for g in gs if g >= 2} | {g + 1 for g in gs if g >= 2}
    chen_li = {2 * g - 3 for g in gs if g >= 2}  # 2^a 10^b 26^c - 3 with a >= 1
    g_plus_3 = {g + 3 for g in gs if g >= 2}
    two_g_plus_3 = {2 * g + 3 for g in gs if g >= 1}
    pow2_plus_3 = {(1 << k) + 3 for k in range(1, 10)}
    pow2_plus_7 = {(1 << k) + 7 for k in range(1, 10)}

    for n in [67, 69, 73, 95, 97, 111, 113]:
        assert n not in two_g_pm1, f"{n} in 2G +/- 1"
        assert n not in g_pm1, f"{n} in G +/- 1"
        assert n not in chen_li, f"{n} in 2^a 10^b 26^c - 3 (a>=1)"
        assert n not in pow2_plus_7, f"{n} in 2^m + 7"
        if n == 67:
            assert n in (g_plus_3 & two_g_plus_3 & pow2_plus_3), "Expected N=67 Z-optimal template hit"
        else:
            assert n not in (g_plus_3 | two_g_plus_3 | pow2_plus_3), f"Unexpected template hit for {n}"
    print("[PASS] Full published-template audit confirmed (only Z-optimal non-optimal hit at N=67).")

    # 4. Headline KLT Q4.6 even ACPs (M = 48, 56) + bridge lengths (M = 8, 12, 16, 20, 24, 28)
    acp_rows = [
        json.loads(l)
        for l in (DATA_DIR / "even_acp_48_56.jsonl").read_text(encoding="utf-8").splitlines()
        if l.strip()
    ]
    assert [r["M"] for r in acp_rows] == [48, 56]
    acp_by_m = {}
    for r in acp_rows:
        M = r["M"]
        p = parse_seq(r["P"])
        q = parse_seq(r["Q"])
        ok, msg = verify_even_acp(p, q, expected_d=r["defect_lag"], expected_val=r["defect_val"])
        assert ok, f"Even ACP M={M} failed: {msg}"
        acp_by_m[M] = (p, q)
    print("[PASS] Headline KLT Q4.6 even ACPs: 2/2 verified (M = 48 [d=24, +2], M = 56 [d=28, +2]).")

    bridge_small_seeds = [
        (3, "+--", "+-+++"),
        (5, "+--++", "+-+----"),
        (7, "+---+--", "+-+--++++"),
        (9, "+++--++-+", "+++++--+-+-"),
        (11, "+++---+--+-", "+++++--++-+-+"),
        (13, "+-----++-+-++", "----+--++---+-+"),
    ]
    for m, xs, ys in bridge_small_seeds:
        x, y = parse_seq(xs), parse_seq(ys)
        ok_g, msg_g = verify_gap2(x, y)
        assert ok_g, f"Small gap-2 m={m} failed: {msg_g}"
        P = x + y
        Q = x + neg_seq(y)
        M = 2 * m + 2
        ok_a, msg_a = verify_even_acp(P, Q, expected_d=M // 2)
        assert ok_a, f"Bridge even ACP M={M} failed: {msg_a}"
    print("[PASS] Bridge KLT Q4.6 even ACPs M = 8, 12, 16, 20, 24, 28 (extending KLT at M=28): 6/6 verified.")

    # 5. Lean 4.36.0 ZcpWitnesses.lean bit-for-bit alignment
    ldefs = parse_lean_list_defs(LEAN_WITNESSES)
    for m, n in [(27, 55), (28, 57), (29, 59), (30, 61), (33, 67), (34, 69), (36, 73)]:
        x = ldefs[f"seed{m}_x"]
        y = ldefs[f"seed{m}_y"]
        assert by_n[n] == (x + y, x + neg_seq(y)), f"Lean mismatch at N={n}"

    for m_g, s_ext, n_3, n_5, M_acp in [(23, -1, 95, 97, 48), (27, 1, 111, 113, 56)]:
        gx = ldefs[f"gap2_{m_g}_x"]
        gy = ldefs[f"gap2_{m_g}_y"]
        ok_g, msg_g = verify_gap2(gx, gy)
        assert ok_g, f"Lean gap2_{m_g} failed: {msg_g}"
        # 4m+3
        sx3 = gx + gy[:-1]
        sy3 = gx + neg_seq(gy)
        assert by_n[n_3] == (sx3 + sy3, sx3 + neg_seq(sy3)), f"Lean gap2 4m+3 mismatch at N={n_3}"
        # even ACP M = 2m+2
        P = gx + gy
        Q = gx + neg_seq(gy)
        assert acp_by_m[M_acp] == (P, Q), f"Lean even ACP mismatch at M={M_acp}"
        # 4m+5
        sx5 = P
        sy5 = Q + [s_ext]
        assert by_n[n_5] == (sx5 + sy5, sx5 + neg_seq(sy5)), f"Lean single-defect 4m+5 mismatch at N={n_5}"

    print("[PASS] Bit-for-bit alignment with lean/ZcpWitnesses.lean confirmed across N=55..61, 67, 69, 73, 95, 97, 111, 113 and M=48, 56.")
    print("ALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
