#!/usr/bin/env python3
"""
Generate two publication-grade PNG figures (both <= 150 KB) from repository data:
  1. figures/fig1_obzcp_coverage_landscape.png:
     Complete odd-length optimal Type-II OB-ZCP landscape N = 3..115,
     Borwein-Ferguson literal 3-entry deletion audit table, exact exclusions,
     and supporting PGP ordinary-multiplier summary.
  2. figures/fig2_autocorrelation_and_nonconcat.png:
     Exact AACF profiles for all 7 newly constructed optimal lengths
     (67, 69, 73, 95, 97, 111, 113), exhaustive N = 3..15 concatenation vs.
     non-concatenation canonical class growth chart, and KLT Q4.6 even ACPs.

Zero external Python dependencies: runs full repository preflight validation
before any render, stages both SVGs and PNGs in an isolated temporary directory,
validates both optimized PNG-8 outputs (<= 150 KB), and atomically replaces
target PNGs only after every check succeeds (guaranteeing zero PNG writes on
corrupted inputs).
"""

import argparse
import collections
import html
import os
import pathlib
import struct
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
import zlib

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
_VERIF_DIR = REPO_ROOT / "verification"
if str(_VERIF_DIR) not in sys.path:
    sys.path.insert(0, str(_VERIF_DIR))

import verify_all as va

FIG1_NAME = "fig1_obzcp_coverage_landscape.png"
FIG2_NAME = "fig2_autocorrelation_and_nonconcat.png"
MAX_PNG_BYTES = 150 * 1024


def esc(s: str) -> str:
    return html.escape(s, quote=True)


def aacf_sum_str(a_str: str, b_str: str) -> list[int]:
    a = va.parse_seq(a_str)
    b = va.parse_seq(b_str)
    return va.aacf_sum(a, b)


def build_fig1_svg(master_rows: list[dict], new7_rows: list[dict]) -> str:
    master_ns = {row["n"] for row in master_rows}
    new7_ns = {row["n"] for row in new7_rows}
    va._require(len(master_ns) == 43, f"fig1 preflight: expected 43 master lengths, got {len(master_ns)}")
    va._require(new7_ns == {67, 69, 73, 95, 97, 111, 113}, f"fig1 preflight: unexpected new7 set {sorted(new7_ns)}")

    odds = list(range(3, 116, 2))
    golay_neighbors = {3, 5, 7, 9, 15, 17, 19, 21, 31, 33, 39, 41, 51, 53, 63, 65, 79, 81, 103, 105}
    earlier_novel = {55, 57, 59}
    earlier_flagged = {61}
    new_spectral = {67, 69, 73}
    new_turyn_gap2 = {95, 97, 111, 113}
    chen_li_open = {77, 101}

    verified_classified = (
        {n for n in odds if n <= 53}
        | golay_neighbors
        | earlier_novel
        | earlier_flagged
        | new_spectral
        | new_turyn_gap2
    )
    va._require(verified_classified == master_ns, "fig1 preflight: landscape categories diverge from master dataset")

    def classify(n: int):
        if n in new_spectral:
            return ("new_spec", "#0B7A75")
        if n in new_turyn_gap2:
            return ("new_gap2", "#D95D39")
        if n in earlier_novel:
            return ("earlier", "#2E6F9E")
        if n in earlier_flagged:
            return ("earlier_flag", "#5C8FB8")
        if n <= 53 or n in golay_neighbors:
            return ("known", "#A6B5C3")
        if n in chen_li_open:
            return ("open_cl", "#E9D8A6")
        return ("open", "#EDF2F4")

    W = 1520
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{W}" viewBox="0 0 {W} {W}">',
        f'<rect width="{W}" height="{W}" fill="#FFFFFF"/>',
        '<text x="50" y="64" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="30" font-weight="700" fill="#14213D">Optimal Odd-Length Type-II Binary ZCPs (Katz-Lee-Trunov Q4.4): Verified Landscape N = 3..115</text>',
        '<text x="50" y="96" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="16.5" fill="#4A5568">Exact optimality: Z = (N + 1) / 2, C(u) = 0 for u in [m+1, 2m], and |C(u)| = 2 for all u in [1, m]. Continuous run extended to N = 3..69; 7 new lengths closed.</text>',
    ]

    cols = 19
    tile_w, tile_h = 68, 76
    gap_x, gap_y = 7, 18
    start_x, start_y = 50, 158
    dx = tile_w + gap_x
    dy = tile_h + gap_y + 8

    lines.append('<rect x="38" y="138" width="1444" height="320" rx="12" fill="#FAFCFF" stroke="#CBD5E0" stroke-width="1.3"/>')

    bx_left = start_x - 6
    bx_right_r0 = start_x + 18 * dx + tile_w + 6
    bx_mid_cut = start_x + 14 * dx + tile_w + 3.5
    by_top = start_y - 6
    by_r0_bot = start_y + tile_h + 9
    by_r1_bot = start_y + dy + tile_h + 6
    step_pts = (
        f"{bx_left},{by_top} {bx_right_r0},{by_top} {bx_right_r0},{by_r0_bot} "
        f"{bx_mid_cut},{by_r0_bot} {bx_mid_cut},{by_r1_bot} {bx_left},{by_r1_bot}"
    )
    lines.append(f'<polygon points="{step_pts}" fill="#0B7A75" fill-opacity="0.07" stroke="#0B7A75" stroke-width="2.2" stroke-dasharray="7,3"/>')
    lines.append(f'<line x1="{bx_left}" y1="128" x2="{bx_right_r0}" y2="128" stroke="#0B7A75" stroke-width="2.0"/>')
    lines.append(f'<line x1="{bx_left}" y1="128" x2="{bx_left}" y2="136" stroke="#0B7A75" stroke-width="2.0"/>')
    lines.append(f'<line x1="{bx_right_r0}" y1="128" x2="{bx_right_r0}" y2="136" stroke="#0B7A75" stroke-width="2.0"/>')
    lines.append('<rect x="425" y="114" width="670" height="22" rx="4" fill="#FFFFFF"/>')
    lines.append('<text x="760" y="130" text-anchor="middle" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="13.5" font-weight="700" fill="#0B7A75">Continuous verified optimal run: N = 3..69 (34 consecutive odd lengths; dashed teal region)</text>')

    for idx, n in enumerate(odds):
        r = idx // cols
        c = idx % cols
        x = start_x + c * dx
        y = start_y + r * dy
        cat, fill = classify(n)
        stroke = "#14213D" if cat in ("new_spec", "new_gap2") else ("#8D99AE" if cat in ("open", "open_cl") else "#5C6B73")
        sw = "2.6" if cat in ("new_spec", "new_gap2") else "1.2"
        txt_col = "#FFFFFF" if cat in ("new_spec", "new_gap2", "earlier", "earlier_flag") else "#14213D"
        sub_col = "#E6FFFA" if cat == "new_spec" else ("#FFF5F0" if cat == "new_gap2" else ("#EBF8FF" if cat in ("earlier", "earlier_flag") else "#4A5568"))

        lines.append(f'<rect x="{x}" y="{y}" width="{tile_w}" height="{tile_h}" rx="8" fill="{fill}" stroke="{stroke}" stroke-width="{sw}"/>')
        lines.append(f'<text x="{x + tile_w/2}" y="{y + 30}" text-anchor="middle" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="22" font-weight="700" fill="{txt_col}">{n}</text>')
        m = (n - 1) // 2
        lines.append(f'<text x="{x + tile_w/2}" y="{y + 50}" text-anchor="middle" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="12.5" fill="{sub_col}">m={m}</text>')
        badge = ""
        if cat == "new_spec":
            badge = "NEW SPEC"
        elif cat == "new_gap2":
            badge = "NEW GAP2"
        elif cat in ("earlier", "earlier_flag"):
            badge = "EARLIER"
        elif n in golay_neighbors and n > 53:
            badge = "2G +/- 1"
        elif cat == "open_cl":
            badge = "2G-3*"
        if badge:
            lines.append(f'<text x="{x + tile_w/2}" y="{y + 67}" text-anchor="middle" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="9.8" font-weight="700" fill="{txt_col}">{esc(badge)}</text>')

    ly = 482
    lines.append(f'<rect x="50" y="{ly}" width="1420" height="150" rx="10" fill="#F8FAFC" stroke="#CBD5E0" stroke-width="1.3"/>')
    lines.append(f'<text x="72" y="{ly + 30}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="17" font-weight="700" fill="#14213D">Legend &amp; Provenance</text>')

    legend_items = [
        ("#0B7A75", "#14213D", "New Optimal (Spectral Half-Word): N = 67 (1st optimal; prior Z-opt only), 69, 73"),
        ("#D95D39", "#14213D", "New Optimal (Turyn Gap-2 / Ext): N = 95, 97, 111, 113 (+ KLT Q4.6 M = 8..28, 48, 56)"),
        ("#2E6F9E", "#5C6B73", "Earlier Stage (First Published Here): N = 55, 57, 59 & N = 61 (Chen-Li caveat)"),
        ("#A6B5C3", "#5C6B73", "Prior Art: Gu et al. (<= 53) & Golay Neighbors 2G +/- 1 (63, 65, 79, 81, 103, 105)"),
        ("#E9D8A6", "#8D99AE", "Open 2G-3* (77, 101): Literal 3-del gave 0 optimal (77 complete B-F; 101 prod/H-reg)"),
        ("#EDF2F4", "#8D99AE", "Open (71 [Sun 2026 Z-opt], 75, 83..93, 99, 107, 109, 115): gap-2 & mag-2 M=36,38 excl."),
    ]
    for i, (col, st, label) in enumerate(legend_items):
        col_idx = i % 2
        row_idx = i // 2
        lx = 72 + col_idx * 702
        ry = ly + 50 + row_idx * 30
        lines.append(f'<rect x="{lx}" y="{ry}" width="20" height="16" rx="3" fill="{col}" stroke="{st}" stroke-width="1.3"/>')
        lines.append(f'<text x="{lx + 30}" y="{ry + 13}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="13.2" fill="#2D3748">{esc(label)}</text>')

    ty = 656
    lw = 680
    lines.append(f'<rect x="50" y="{ty}" width="{lw}" height="384" rx="10" fill="#F8FAFC" stroke="#CBD5E0" stroke-width="1.3"/>')
    lines.append(f'<text x="72" y="{ty + 34}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="17.5" font-weight="700" fill="#14213D">Literal 3-Entry Deletion Audit (Deduplicated Per-Source Counts)</text>')
    lines.append(f'<text x="72" y="{ty + 58}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="13.2" fill="#4A5568">Complete Borwein-Ferguson Golay census (L &lt;= 80) + structured families (L = 100*, 104*)</text>')

    headers = ["Golay L", "N = L-3", "Golay Reps", "Distinct Pairs", "Z-opt (Dist)", "Optimal"]
    col_xs = [72, 150, 236, 348, 482, 594]
    hy = ty + 94
    lines.append(f'<rect x="64" y="{hy - 18}" width="{lw - 28}" height="28" rx="4" fill="#14213D"/>')
    for htxt, hx in zip(headers, col_xs):
        lines.append(f'<text x="{hx}" y="{hy}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="13" font-weight="700" fill="#FFFFFF">{esc(htxt)}</text>')

    rows = [
        ("32", "29", "480", "191.1 M", "141,579", "16"),
        ("40", "37", "304", "473.5 M", "182,402", "0"),
        ("52", "49", "16", "123.9 M", "24,406", "0"),
        ("64", "61", "5,760", "157.3 B", "9,370,975", "0"),
        ("80", "77", "3,216", "340.7 B", "11,297,926", "0"),
        ("100*", "97", "256", "105.0 B", "96,656", "0"),
        ("104*", "101", "144", "74.6 B", "1,298,732", "0"),
    ]
    for idx, rvals in enumerate(rows):
        ry_row = hy + 32 + idx * 33
        if idx % 2 == 1:
            lines.append(f'<rect x="64" y="{ry_row - 20}" width="{lw - 28}" height="28" fill="#EDF2F4"/>')
        for j, (val, hx) in enumerate(zip(rvals, col_xs)):
            col = "#D95D39" if (j == 5 and val == "0") else ("#0B7A75" if j == 5 else "#14213D")
            wt = "700" if j in (1, 5) else "400"
            lines.append(f'<text x="{hx}" y="{ry_row}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="13.5" font-weight="{wt}" fill="{col}">{esc(val)}</text>')
    lines.append(f'<text x="72" y="{ty + 366}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="12" fill="#4A5568">*Restricted families: 100 = 10x10 products; 104 = prod + H-reg. Audits literal deletion only.</text>')

    rx = 754
    rw = 716
    lines.append(f'<rect x="{rx}" y="{ty}" width="{rw}" height="384" rx="10" fill="#F8FAFC" stroke="#CBD5E0" stroke-width="1.3"/>')
    lines.append(f'<text x="{rx + 22}" y="{ty + 34}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="17.5" font-weight="700" fill="#14213D">Exact Exclusions &amp; Supporting PGP Multiplier Bounds</text>')
    lines.append(f'<text x="{rx + 22}" y="{ty + 58}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="13.2" fill="#4A5568">Exhaustive integer sieves and Gaussian-cyclotomic ordinary-multiplier restrictions</text>')

    ex_items = [
        ("Gap-2 (m, m+2) Unrestricted", "m = 1..28 exhaustive: ONLY {1,2,3,5,7,9,11,13,23,27}"),
        ("Gap-2 Skew-Symmetric", "Odd m = 1..55 exhaustive: ONLY Turyn TS(n+1) orders"),
        ("Single-Defect Even ACP", "M = 36, 38 magnitude-2 exhaustive: 0 hits"),
        ("Two-Defect Even ACP", "M = 36 magnitude-2 exhaustive: 0 hits (2.52M words)"),
        ("PGP Frontier (2026-12-30)", "Smallest unresolved on historical list: 170, 178, 218"),
        ("PGP(170) Ordinary Mult.", "Restricted to {1, 69}; cross-proj rules out g=21"),
        ("PGP(178) Ordinary Mult.", "Restricted to {1} ONLY (order 11: vatskishan03)"),
        ("PGP(218) Ordinary Mult.", "Restricted to {1, 45, 63} (orders 9,27: vatskishan03)"),
    ]
    for idx, (k, v) in enumerate(ex_items):
        iy = ty + 92 + idx * 34
        if idx % 2 == 1:
            lines.append(f'<rect x="{rx + 14}" y="{iy - 18}" width="{rw - 28}" height="28" fill="#EDF2F4"/>')
        lines.append(f'<text x="{rx + 22}" y="{iy}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="12.8" font-weight="700" fill="#14213D">{esc(k)}:</text>')
        lines.append(f'<text x="{rx + 236}" y="{iy}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="12.8" fill="#2D3748">{esc(v)}</text>')

    by = 1068
    lines.append(f'<rect x="50" y="{by}" width="1420" height="218" rx="12" fill="#14213D"/>')
    lines.append(f'<text x="78" y="{by + 38}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="20" font-weight="700" fill="#FFFFFF">Verified Results &amp; Pure Init-Only Lean 4.36.0 Machine-Checked Summary</text>')
    bullets = [
        "1. Seven new optimal Type-II OB-ZCPs closed & Lean 4.36.0 certified (0 sorry, 0 native_decide, standard axioms): N = 67, 69, 73, 95, 97, 111, 113.",
        "2. Algebraic bridges formalized in pure Init-only Lean 4: gap2_doubling (4m+3) & single_defect_extension (4m+5); KLT Q4.6 bridge covers M = 8..28, 48, 56.",
        "3. Literal 3-entry deletion model audited: Lean Impossibility A, B, C + 678.1B distinct pairs (0 optimal at L >= 40; computational audit, does not refute SPIE 2023).",
        "4. Non-concatenation structure: exhaustive census N = 3..15 (majority at N = 13, 15), Lean N = 5 split forcing, and formal not IsSymConcat exclusion at 4k +/- 1.",
        "5. Open boundaries: no new infinite length family outside 2G +/- 1 proved; 13 odd lengths <= 113 (incl. 71 [Sun 2026 Z-opt], 75, 77, 101) & PGP(170, 178, 218) open.",
    ]
    for i, btxt in enumerate(bullets):
        lines.append(f'<text x="78" y="{by + 74 + i * 28}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="13.8" fill="#E2E8F0">{esc(btxt)}</text>')

    lines.append("</svg>")
    return "\n".join(lines)


def build_fig2_svg(wits: list[dict], even_acps: list[dict]) -> str:
    va._require(len(wits) == 7, f"fig2 preflight: expected 7 new witnesses, got {len(wits)}")
    va._require(len(even_acps) == 2, f"fig2 preflight: expected 2 even ACPs, got {len(even_acps)}")

    W = 1520
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{W}" viewBox="0 0 {W} {W}">',
        f'<rect width="{W}" height="{W}" fill="#FFFFFF"/>',
        '<text x="50" y="64" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="30" font-weight="700" fill="#14213D">Exact Aperiodic Autocorrelation Profiles (7 New Optimal Lengths) &amp; Non-Concatenation Census</text>',
        '<text x="50" y="96" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="16.5" fill="#4A5568">Top: Direct integer C(u) = R_A(u) + R_B(u) for all lags u = 1..N-1 (exact +/-2 outside ZCZ, exact 0 inside ZCZ). Bottom: Exhaustive N = 3..15 class growth &amp; KLT Q4.6 pairs.</text>',
    ]

    lx, ly, lw = 50, 126, 1420
    row_h = 100
    row_gap = 12
    for idx, w in enumerate(wits):
        n = w["n"]
        m = (n - 1) // 2
        c = aacf_sum_str(w["A"], w["B"])
        va._require(c[0] == 2 * n, f"fig2 N={n}: C(0)={c[0]} != {2 * n}")
        va._require(all(abs(c[u]) == 2 for u in range(1, m + 1)), f"fig2 N={n}: out-of-zone |C(u)| != 2")
        va._require(all(c[u] == 0 for u in range(m + 1, n)), f"fig2 N={n}: ZCZ violation")

        y0 = ly + idx * (row_h + row_gap)
        mid_y = y0 + 56
        lines.append(f'<rect x="{lx}" y="{y0}" width="{lw}" height="{row_h}" rx="8" fill="#F8FAFC" stroke="#CBD5E0" stroke-width="1.2"/>')

        plot_x0 = lx + 175
        plot_w = lw - 200
        zcz_x = plot_x0 + (m / (n - 1)) * plot_w
        lines.append(f'<rect x="{zcz_x:.1f}" y="{y0 + 20}" width="{plot_x0 + plot_w - zcz_x:.1f}" height="70" fill="#E6FFFA" opacity="0.85"/>')
        lines.append(f'<line x1="{plot_x0}" y1="{mid_y}" x2="{plot_x0 + plot_w}" y2="{mid_y}" stroke="#718096" stroke-width="1.1"/>')
        lines.append(f'<line x1="{plot_x0}" y1="{mid_y - 24}" x2="{plot_x0 + plot_w}" y2="{mid_y - 24}" stroke="#CBD5E0" stroke-width="0.9" stroke-dasharray="4,3"/>')
        lines.append(f'<line x1="{plot_x0}" y1="{mid_y + 24}" x2="{plot_x0 + plot_w}" y2="{mid_y + 24}" stroke="#CBD5E0" stroke-width="0.9" stroke-dasharray="4,3"/>')
        lines.append(f'<line x1="{zcz_x:.1f}" y1="{y0 + 18}" x2="{zcz_x:.1f}" y2="{y0 + 92}" stroke="#0B7A75" stroke-width="1.8" stroke-dasharray="5,3"/>')

        src = "Spectral Half-Word" if n in (67, 69, 73) else ("Gap-2 (4m+3, TS)" if n in (95, 111) else "Single-Defect (4m+5)")
        accent = "#0B7A75" if n in (67, 69, 73) else "#D95D39"
        lines.append(f'<text x="{lx + 16}" y="{y0 + 38}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="19" font-weight="700" fill="{accent}">N = {n}</text>')
        lines.append(f'<text x="{lx + 16}" y="{y0 + 60}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="13" fill="#2D3748">Z = {m+1}, m = {m}</text>')
        lines.append(f'<text x="{lx + 16}" y="{y0 + 80}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="11.5" fill="#718096">{esc(src)}</text>')

        for u in range(1, n):
            ux = plot_x0 + ((u - 0.5) / (n - 1)) * plot_w
            val = c[u]
            if val != 0:
                uy = mid_y - (val * 12)
                scol = "#0B7A75" if val > 0 else "#D95D39"
                lines.append(f'<line x1="{ux:.1f}" y1="{mid_y}" x2="{ux:.1f}" y2="{uy}" stroke="{scol}" stroke-width="2.4"/>')
                lines.append(f'<circle cx="{ux:.1f}" cy="{uy}" r="2.8" fill="{scol}"/>')
            else:
                lines.append(f'<circle cx="{ux:.1f}" cy="{mid_y}" r="2.0" fill="#2B6CB0"/>')

        if idx == 0:
            lines.append(f'<text x="{plot_x0 - 8}" y="{mid_y - 20}" text-anchor="end" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="11.5" font-weight="600" fill="#4A5568">+2</text>')
            lines.append(f'<text x="{plot_x0 - 8}" y="{mid_y + 28}" text-anchor="end" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="11.5" font-weight="600" fill="#4A5568">-2</text>')
            lines.append(f'<text x="{(zcz_x + plot_x0 + plot_w)/2:.1f}" y="{y0 + 36}" text-anchor="middle" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="13.5" font-weight="700" fill="#0B7A75">Type-II Zero-Correlation Zone: C(u) = 0 for all u in [m+1, 2m]</text>')
            lines.append(f'<text x="{(plot_x0 + zcz_x)/2:.1f}" y="{y0 + 16}" text-anchor="middle" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="12.5" font-weight="700" fill="#4A5568">Out-of-Zone Lags u in [1, m]: Exact |C(u)| = 2 (Zero Violations)</text>')

    lines.append(f'<text x="{lx + 175 + (lw - 200)/2}" y="{ly + 7*(row_h + row_gap) + 18}" text-anchor="middle" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="14" font-weight="600" fill="#2D3748">Normalized shift position u / (N - 1): left half = out-of-zone [1, m], right half = Type-II ZCZ [m+1, 2m]</text>')

    bx, by, bw_panel, bh_panel = 50, 956, 760, 490
    lines.append(f'<rect x="{bx}" y="{by}" width="{bw_panel}" height="{bh_panel}" rx="10" fill="#F8FAFC" stroke="#CBD5E0" stroke-width="1.3"/>')
    lines.append(f'<text x="{bx + 24}" y="{by + 36}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="19" font-weight="700" fill="#14213D">Exhaustive Optimal Class Census (N = 3..15)</text>')
    lines.append(f'<text x="{bx + 24}" y="{by + 60}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="13.5" fill="#4A5568">Canonical AACF classes (64-element group): Symmetry-Concatenation vs Non-Concatenation</text>')

    census = [
        (3, 1, 0),
        (5, 3, 0),
        (7, 7, 2),
        (9, 18, 10),
        (11, 21, 17),
        (13, 43, 45),
        (15, 86, 89),
    ]
    cx0, cy0, cw, ch = bx + 68, by + 95, bw_panel - 102, 310
    max_y = 100
    for yv in [0, 25, 50, 75, 100]:
        gy = cy0 + ch - (yv / max_y) * ch
        lines.append(f'<line x1="{cx0}" y1="{gy:.1f}" x2="{cx0 + cw}" y2="{gy:.1f}" stroke="#E2E8F0" stroke-width="1.1"/>')
        lines.append(f'<text x="{cx0 - 10}" y="{gy + 5:.1f}" text-anchor="end" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="13" fill="#4A5568">{yv}</text>')

    bar_group_w = cw / len(census)
    bw = 30
    for i, (nv, cc, nc) in enumerate(census):
        gx = cx0 + i * bar_group_w + bar_group_w / 2
        h_cc = (cc / max_y) * ch
        h_nc = (nc / max_y) * ch
        lines.append(f'<rect x="{gx - bw - 3:.1f}" y="{cy0 + ch - h_cc:.1f}" width="{bw}" height="{h_cc:.1f}" rx="4" fill="#2E6F9E"/>')
        lines.append(f'<rect x="{gx + 3:.1f}" y="{cy0 + ch - h_nc:.1f}" width="{bw}" height="{h_nc:.1f}" rx="4" fill="#D95D39"/>')
        lines.append(f'<text x="{gx - bw/2 - 3:.1f}" y="{cy0 + ch - h_cc - 7:.1f}" text-anchor="middle" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="12.5" font-weight="700" fill="#2E6F9E">{cc}</text>')
        lines.append(f'<text x="{gx + bw/2 + 3:.1f}" y="{cy0 + ch - h_nc - 7:.1f}" text-anchor="middle" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="12.5" font-weight="700" fill="#D95D39">{nc}</text>')
        lines.append(f'<text x="{gx:.1f}" y="{cy0 + ch + 24}" text-anchor="middle" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="13.5" font-weight="700" fill="#14213D">N = {nv}</text>')

    lines.append(f'<rect x="{cx0 + 18}" y="{cy0 + 12}" width="16" height="16" rx="3" fill="#2E6F9E"/>')
    lines.append(f'<text x="{cx0 + 42}" y="{cy0 + 25}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="13.5" fill="#14213D">Symmetry-Concatenation Classes</text>')
    lines.append(f'<rect x="{cx0 + 18}" y="{cy0 + 38}" width="16" height="16" rx="3" fill="#D95D39"/>')
    lines.append(f'<text x="{cx0 + 42}" y="{cy0 + 51}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="13.5" fill="#14213D">Non-Concatenation Classes (majority at N = 13, 15)</text>')
    lines.append(f'<text x="{bx + 24}" y="{by + bh_panel - 20}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="12.8" fill="#4A5568">N = 3, 5 forced to concatenation (Lean: n5_zopt_is_sym_concat); non-concat begins at N = 7.</text>')

    ex, ey, ew, eh = 834, 956, 636, 490
    lines.append(f'<rect x="{ex}" y="{ey}" width="{ew}" height="{eh}" rx="10" fill="#F8FAFC" stroke="#CBD5E0" stroke-width="1.3"/>')
    lines.append(f'<text x="{ex + 24}" y="{ey + 36}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="19" font-weight="700" fill="#14213D">KLT Question 4.6: Even Almost-Complementary Pairs</text>')
    lines.append(f'<text x="{ex + 24}" y="{ey + 60}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="13.2" fill="#4A5568">Bridge covers M = 8, 12, 16, 20, 24, 28, 48, 56 (extends KLT at 28, 48, 56)</text>')

    for idx, item in enumerate(even_acps):
        M = item["M"]
        c = aacf_sum_str(item["P"], item["Q"])
        va._require(c[0] == 2 * M, f"fig2 even ACP M={M}: C(0)={c[0]} != {2 * M}")
        nz = [(u, c[u]) for u in range(1, M) if c[u] != 0]
        va._require(nz == [(M // 2, 2)], f"fig2 even ACP M={M}: unexpected nonzero lags {nz[:5]}")

        sy = ey + 96 + idx * 175
        s_mid = sy + 112
        lines.append(f'<rect x="{ex + 20}" y="{sy}" width="{ew - 40}" height="150" rx="8" fill="#FFFFFF" stroke="#CBD5E0" stroke-width="1.1"/>')
        lines.append(f'<text x="{ex + 36}" y="{sy + 28}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="16" font-weight="700" fill="#D95D39">M = {M} (from Turyn TS({13 if M == 48 else 15}) via gap-2 m = {23 if M == 48 else 27})</text>')
        lines.append(f'<text x="{ex + 36}" y="{sy + 48}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="12.2" fill="#4A5568">C(0)={2*M}; C(u)=0 for 1 &lt;= u &lt; {M}, u != {M//2}; C({M//2})=+2 -&gt; N = {2*M-1}, {2*M+1}</text>')

        px0 = ex + 44
        pw = ew - 88
        lines.append(f'<line x1="{px0}" y1="{s_mid}" x2="{px0 + pw}" y2="{s_mid}" stroke="#718096" stroke-width="1.1"/>')
        for u in range(1, M):
            ux = px0 + ((u - 0.5) / (M - 1)) * pw
            val = c[u]
            if val != 0:
                uy = s_mid - 26
                lines.append(f'<line x1="{ux:.1f}" y1="{s_mid}" x2="{ux:.1f}" y2="{uy}" stroke="#D95D39" stroke-width="3.2"/>')
                lines.append(f'<circle cx="{ux:.1f}" cy="{uy}" r="4.5" fill="#D95D39"/>')
                lines.append(f'<text x="{ux:.1f}" y="{uy - 9}" text-anchor="middle" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="11.5" font-weight="700" fill="#D95D39">d={u}: +2</text>')
            else:
                lines.append(f'<circle cx="{ux:.1f}" cy="{s_mid}" r="2.2" fill="#0B7A75"/>')
        lines.append(f'<text x="{px0}" y="{s_mid + 22}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="11" fill="#4A5568">u = 1</text>')
        lines.append(f'<text x="{px0 + pw}" y="{s_mid + 22}" text-anchor="end" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="11" fill="#4A5568">u = {M-1}</text>')

    lines.append(f'<text x="{ex + 24}" y="{ey + eh - 20}" font-family="Helvetica Neue, Helvetica, Arial, sans-serif" font-size="12.5" fill="#4A5568">Both M = 48 and M = 56 are certified in Lean 4.36.0 (even_acp48_valid, even_acp56_valid).</text>')
    lines.append("</svg>")
    return "\n".join(lines)


def _validate_svg_xml(svg_text: str, label: str) -> None:
    va._require("\u2014" not in svg_text and "\u2013" not in svg_text, f"{label}: SVG contains em/en dash")
    try:
        root = ET.fromstring(svg_text)
    except ET.ParseError as exc:
        raise ValueError(f"{label}: invalid SVG XML: {exc}") from exc
    va._require(root.tag.endswith("svg"), f"{label}: unexpected SVG root tag {root.tag!r}")


def preflight_and_build_svgs(repo_root: pathlib.Path) -> tuple[str, str]:
    """Run full repository verification and build + validate both SVGs in memory (zero writes)."""
    va.verify_repo(repo_root, verbose=False)
    data_dir = repo_root / "data"
    master_rows = va.read_strict_jsonl(data_dir / "all_witnesses_3_to_113.jsonl")
    new7_rows = va.read_strict_jsonl(data_dir / "new_7_open_witnesses.jsonl")
    even_acps = va.read_strict_jsonl(data_dir / "even_acp_48_56.jsonl")

    svg1 = build_fig1_svg(master_rows, new7_rows)
    svg2 = build_fig2_svg(new7_rows, even_acps)
    _validate_svg_xml(svg1, "fig1")
    _validate_svg_xml(svg2, "fig2")
    return svg1, svg2


# --- Pure-Python PNG reader, whitespace cropper, and PNG-8 palette optimizer ---


def _paeth(a: int, b: int, c: int) -> int:
    p = a + b - c
    pa = abs(p - a)
    pb = abs(p - b)
    pc = abs(p - c)
    if pa <= pb and pa <= pc:
        return a
    if pb <= pc:
        return b
    return c


def _read_png_rgb(path: pathlib.Path) -> tuple[int, int, list[bytes]]:
    data = path.read_bytes()
    va._require(len(data) > 33 and data[:8] == b"\x89PNG\r\n\x1a\n", f"{path}: invalid PNG signature")
    pos = 8
    idat = bytearray()
    w = h = bd = ct = 0
    seen_ihdr = False
    seen_iend = False
    while pos < len(data):
        va._require(pos + 12 <= len(data), f"{path}: truncated PNG chunk header")
        length = struct.unpack(">I", data[pos : pos + 4])[0]
        ctype = data[pos + 4 : pos + 8]
        va._require(pos + 12 + length <= len(data), f"{path}: truncated PNG chunk {ctype!r}")
        chunk = data[pos + 8 : pos + 8 + length]
        crc = struct.unpack(">I", data[pos + 8 + length : pos + 12 + length])[0]
        va._require(crc == (zlib.crc32(ctype + chunk) & 0xFFFFFFFF), f"{path}: PNG CRC mismatch in {ctype!r}")
        pos += 12 + length
        if ctype == b"IHDR":
            va._require(not seen_ihdr and length == 13, f"{path}: invalid IHDR")
            w, h, bd, ct, comp, flt, inter = struct.unpack(">IIBBBBB", chunk)
            va._require(
                w > 0 and h > 0 and bd == 8 and ct in (2, 6) and comp == 0 and flt == 0 and inter == 0,
                f"{path}: unsupported IHDR ({w}x{h}, bd={bd}, ct={ct}, inter={inter})",
            )
            seen_ihdr = True
        elif ctype == b"IDAT":
            va._require(seen_ihdr, f"{path}: IDAT before IHDR")
            idat.extend(chunk)
        elif ctype == b"IEND":
            va._require(length == 0, f"{path}: non-empty IEND")
            seen_iend = True
            break

    va._require(seen_ihdr and seen_iend and len(idat) > 0, f"{path}: incomplete PNG")
    raw = zlib.decompress(bytes(idat))
    bpp = 4 if ct == 6 else 3
    stride = w * bpp
    va._require(len(raw) == h * (stride + 1), f"{path}: unexpected decompressed PNG byte length")
    rows = []
    prev = bytearray(stride)
    idx = 0
    for _ in range(h):
        ftype = raw[idx]
        va._require(ftype in (0, 1, 2, 3, 4), f"{path}: unsupported PNG filter type {ftype}")
        idx += 1
        cur = bytearray(raw[idx : idx + stride])
        idx += stride
        if ftype == 1:
            for i in range(bpp, stride):
                cur[i] = (cur[i] + cur[i - bpp]) & 0xFF
        elif ftype == 2:
            for i in range(stride):
                cur[i] = (cur[i] + prev[i]) & 0xFF
        elif ftype == 3:
            for i in range(stride):
                a = cur[i - bpp] if i >= bpp else 0
                cur[i] = (cur[i] + ((a + prev[i]) >> 1)) & 0xFF
        elif ftype == 4:
            for i in range(stride):
                a = cur[i - bpp] if i >= bpp else 0
                b = prev[i]
                c = prev[i - bpp] if i >= bpp else 0
                cur[i] = (cur[i] + _paeth(a, b, c)) & 0xFF
        prev = cur
        if bpp == 4:
            rgb = bytearray(w * 3)
            for x in range(w):
                a = cur[4 * x + 3]
                if a == 255:
                    rgb[3 * x : 3 * x + 3] = cur[4 * x : 4 * x + 3]
                else:
                    inv = 255 - a
                    rgb[3 * x] = (cur[4 * x] * a + 255 * inv) // 255
                    rgb[3 * x + 1] = (cur[4 * x + 1] * a + 255 * inv) // 255
                    rgb[3 * x + 2] = (cur[4 * x + 2] * a + 255 * inv) // 255
            rows.append(bytes(rgb))
        else:
            rows.append(bytes(cur))
    return w, h, rows


def _png_chunk(ctype: bytes, data: bytes) -> bytes:
    crc = zlib.crc32(ctype + data) & 0xFFFFFFFF
    return struct.pack(">I", len(data)) + ctype + data + struct.pack(">I", crc)


def optimize_png_palette_bytes(
    src_png: pathlib.Path, max_colors: int = 64, crop_bottom_white: bool = True
) -> tuple[int, int, bytes]:
    """Crop bottom white margin and encode crisp indexed PNG-8 bytes."""
    va._require(1 <= max_colors <= 256, f"Invalid max_colors={max_colors}")
    w, h, rows = _read_png_rgb(src_png)
    white_row = b"\xff" * (w * 3)
    if crop_bottom_white:
        last_nonwhite = h - 1
        while last_nonwhite > 0 and rows[last_nonwhite] == white_row:
            last_nonwhite -= 1
        pad = min(24, h - 1 - last_nonwhite)
        rows = rows[: last_nonwhite + 1 + pad]
        h = len(rows)

    counts = collections.Counter()
    for r in rows:
        for i in range(0, w * 3, 3):
            key = (r[i] >> 3, r[i + 1] >> 3, r[i + 2] >> 3)
            counts[key] += 1

    top_buckets = [b for b, _ in counts.most_common(max_colors)]
    sum_rgb = {b: [0, 0, 0, 0] for b in top_buckets}
    for r in rows:
        for i in range(0, w * 3, 3):
            b = (r[i] >> 3, r[i + 1] >> 3, r[i + 2] >> 3)
            if b in sum_rgb:
                acc = sum_rgb[b]
                acc[0] += r[i]
                acc[1] += r[i + 1]
                acc[2] += r[i + 2]
                acc[3] += 1

    palette = []
    for b in top_buckets:
        sr, sg, sb, cnt = sum_rgb[b]
        if b == (31, 31, 31):
            palette.append((255, 255, 255))
        else:
            palette.append((sr // cnt, sg // cnt, sb // cnt))

    bucket_to_idx = {}
    for b in counts:
        br = (b[0] << 3) + 4
        bg = (b[1] << 3) + 4
        bb = (b[2] << 3) + 4
        best_i = 0
        best_d = 1 << 30
        for idx, (pr, pg, pb) in enumerate(palette):
            d = (br - pr) ** 2 + (bg - pg) ** 2 + (bb - pb) ** 2
            if d < best_d:
                best_d = d
                best_i = idx
        bucket_to_idx[b] = best_i

    raw_none = bytearray()
    for r in rows:
        raw_none.append(0)
        line = bytearray(w)
        for x in range(w):
            i = 3 * x
            line[x] = bucket_to_idx[(r[i] >> 3, r[i + 1] >> 3, r[i + 2] >> 3)]
        raw_none.extend(line)

    comp = zlib.compress(bytes(raw_none), level=9)
    plte = b"".join(struct.pack("BBB", r, g, b) for r, g, b in palette)
    ihdr = struct.pack(">IIBBBBB", w, h, 8, 3, 0, 0, 0)
    out = (
        b"\x89PNG\r\n\x1a\n"
        + _png_chunk(b"IHDR", ihdr)
        + _png_chunk(b"PLTE", plte)
        + _png_chunk(b"IDAT", comp)
        + _png_chunk(b"IEND", b"")
    )
    return w, h, out


def _render_svg_in_staging(
    stage_dir: pathlib.Path, stem: str, svg_text: str, size: int = 1280, max_colors: int = 48
) -> tuple[int, int, bytes]:
    svg_path = stage_dir / f"{stem}.svg"
    svg_path.write_bytes(svg_text.encode("utf-8"))
    res = subprocess.run(
        ["qlmanage", "-t", "-s", str(size), "-o", str(stage_dir), str(svg_path)],
        capture_output=True,
    )
    ql_out = stage_dir / (svg_path.name + ".png")
    va._require(
        res.returncode == 0 and ql_out.is_file(),
        f"qlmanage failed for {stem}: rc={res.returncode} stderr={res.stderr!r}",
    )
    w, h, png_bytes = optimize_png_palette_bytes(ql_out, max_colors=max_colors, crop_bottom_white=True)
    va.validate_png_bytes(png_bytes, f"{stem}.png", max_bytes=MAX_PNG_BYTES)
    return w, h, png_bytes


def _atomic_write_pngs(output_dir: pathlib.Path, payloads: list[tuple[str, bytes]]) -> None:
    """Pre-check destinations, write staged temp files in output_dir, fsync, and atomically os.replace all PNGs."""
    va._require(not output_dir.is_file(), f"Output directory path is a regular file: {output_dir}")
    output_dir.mkdir(parents=True, exist_ok=True)
    for fname, _ in payloads:
        dest = output_dir / fname
        va._require(not os.path.islink(dest), f"Output destination must not be a symlink: {dest}")
        va._require(not dest.is_dir(), f"Output destination is a directory, not a file: {dest}")
    staged: list[tuple[pathlib.Path, pathlib.Path]] = []
    try:
        for fname, data in payloads:
            fd, tmp_name = tempfile.mkstemp(prefix=f".{fname}.tmp.", dir=str(output_dir))
            tmp_path = pathlib.Path(tmp_name)
            try:
                with os.fdopen(fd, "wb") as fh:
                    fh.write(data)
                    fh.flush()
                    os.fsync(fh.fileno())
            except Exception:
                tmp_path.unlink(missing_ok=True)
                raise
            staged.append((tmp_path, output_dir / fname))
        for tmp_path, final_path in staged:
            os.replace(tmp_path, final_path)
    except Exception:
        for tmp_path, _ in staged:
            tmp_path.unlink(missing_ok=True)
        raise


def generate_figures(
    repo_root: pathlib.Path,
    output_dir: pathlib.Path | None = None,
    check_only: bool = False,
    verbose: bool = True,
) -> tuple[tuple[int, int, int], tuple[int, int, int]]:
    """Run full preflight validation, then render (or check-only with zero writes)."""
    svg1, svg2 = preflight_and_build_svgs(repo_root)
    if check_only:
        if verbose:
            print(
                f"[PASS] Preflight check-only succeeded (zero files written): "
                f"fig1 SVG={len(svg1)} bytes, fig2 SVG={len(svg2)} bytes."
            )
        return (0, 0, len(svg1)), (0, 0, len(svg2))

    target_dir = (repo_root / "figures") if output_dir is None else pathlib.Path(output_dir)

    # Render and verify BOTH figures in an isolated temp dir before touching target_dir
    with tempfile.TemporaryDirectory(prefix="obzcp_fig_stage_") as td:
        stage_dir = pathlib.Path(td)
        w1, h1, b1 = _render_svg_in_staging(stage_dir, "fig1_obzcp_coverage_landscape", svg1, size=1280, max_colors=48)
        w2, h2, b2 = _render_svg_in_staging(stage_dir, "fig2_autocorrelation_and_nonconcat", svg2, size=1280, max_colors=48)

    _atomic_write_pngs(target_dir, [(FIG1_NAME, b1), (FIG2_NAME, b2)])
    if verbose:
        print(f"fig1: ok=True, {w1}x{h1}, {len(b1)} bytes ({len(b1)/1024:.1f} KB)")
        print(f"fig2: ok=True, {w2}x{h2}, {len(b2)} bytes ({len(b2)/1024:.1f} KB)")
    return (w1, h1, len(b1)), (w2, h2, len(b2))


def run_selftest(repo_root: pathlib.Path) -> None:
    """Pre-validate shipped baseline, verify zero PNG writes on hostile inputs, test staged render."""
    print("[SELFTEST] Pre-validating shipped baseline (--check-only, zero writes)...")
    generate_figures(repo_root, check_only=True, verbose=False)

    script_path = str(pathlib.Path(__file__).resolve())
    with tempfile.TemporaryDirectory(prefix="obzcp_fig_selftest_") as td:
        td_path = pathlib.Path(td)

        # 1. Verify --check-only via subprocess on symlinked clean repo
        clean_repo = td_path / "clean_repo"
        va._copy_repo_for_selftest(repo_root, clean_repo)
        link_repo = td_path / "clean_link"
        link_repo.symlink_to(clean_repo)

        proc_chk = subprocess.run(
            va.python_subprocess_cmd(script_path, str(link_repo), "--check-only"),
            capture_output=True,
            env=va.subprocess_env(),
        )
        va._require(proc_chk.returncode == 0, f"SELFTEST FAILED: --check-only failed on clean link: {proc_chk.stderr!r}")

        # 2. Verify full staged render into an isolated temp output dir (never touching repo PNGs)
        out_dir = td_path / "staged_out"
        proc_ren = subprocess.run(
            va.python_subprocess_cmd(script_path, str(clean_repo), "--output-dir", str(out_dir)),
            capture_output=True,
            env=va.subprocess_env(),
        )
        va._require(proc_ren.returncode == 0, f"SELFTEST FAILED: staged render failed: {proc_ren.stderr!r}")
        for fname in (FIG1_NAME, FIG2_NAME):
            p = out_dir / fname
            va._require(p.is_file(), f"SELFTEST FAILED: missing staged output {fname}")
            va.validate_png_bytes(p.read_bytes(), fname, max_bytes=MAX_PNG_BYTES)

        # 3. Hostile corruption matrix: guarantee ZERO PNG writes to output_dir on corrupted inputs
        sentinel1 = b"SENTINEL_FIG1_DO_NOT_OVERWRITE_0001"
        sentinel2 = b"SENTINEL_FIG2_DO_NOT_OVERWRITE_0002"
        corruptions = [
            (
                "corrupt_new7_bitflip",
                "data/new_7_open_witnesses.jsonl",
                lambda b: b.replace(b'"+++-+-+--', b'"-++-+-+--', 1),
            ),
            (
                "corrupt_new7_dup_key",
                "data/new_7_open_witnesses.jsonl",
                lambda b: b.replace(b'"n":67,', b'"n":67,"n":67,', 1),
            ),
            (
                "corrupt_new7_crlf",
                "data/new_7_open_witnesses.jsonl",
                lambda b: b.replace(b"\n", b"\r\n", 1),
            ),
            (
                "corrupt_even_acp",
                "data/even_acp_48_56.jsonl",
                lambda b: b.replace(b'"defect_val":2', b'"defect_val":-2', 1),
            ),
            (
                "corrupt_zenodo",
                ".zenodo.json",
                lambda b: b.replace(b'"v1.0.1"', b'"v9.9.9"', 1),
            ),
            (
                "corrupt_readme",
                "README.md",
                lambda b: b + b"tamper\n",
            ),
        ]

        for name, rel, mutator in corruptions:
            bad_repo = td_path / f"bad_{name}"
            va._copy_repo_for_selftest(repo_root, bad_repo)
            bad_out = td_path / f"out_{name}"
            bad_out.mkdir(parents=True, exist_ok=True)
            s1_path = bad_out / FIG1_NAME
            s2_path = bad_out / FIG2_NAME
            s1_path.write_bytes(sentinel1)
            s2_path.write_bytes(sentinel2)
            m1_before = s1_path.stat().st_mtime_ns
            m2_before = s2_path.stat().st_mtime_ns

            target_file = bad_repo / rel
            orig_bytes = target_file.read_bytes()
            mutated = mutator(orig_bytes)
            va._require(mutated != orig_bytes, f"SELFTEST bug: mutation {name} was a no-op")
            target_file.write_bytes(mutated)

            proc = subprocess.run(
                va.python_subprocess_cmd(script_path, str(bad_repo), "--output-dir", str(bad_out)),
                capture_output=True,
                env=va.subprocess_env(),
            )
            va._require(proc.returncode != 0, f"SELFTEST FAILED: {name} unexpectedly succeeded!")
            va._require(s1_path.read_bytes() == sentinel1, f"SELFTEST FAILED: {name} overwrote fig1 PNG!")
            va._require(s2_path.read_bytes() == sentinel2, f"SELFTEST FAILED: {name} overwrote fig2 PNG!")
            va._require(s1_path.stat().st_mtime_ns == m1_before, f"SELFTEST FAILED: {name} touched fig1 mtime!")
            va._require(s2_path.stat().st_mtime_ns == m2_before, f"SELFTEST FAILED: {name} touched fig2 mtime!")
            va._require(
                sorted(os.listdir(bad_out)) == sorted([FIG1_NAME, FIG2_NAME]),
                f"SELFTEST FAILED: {name} left stray files in output dir: {os.listdir(bad_out)}",
            )

        # 3b. Surplus Lean placements (nested, root, uppercase .LEAN, __pycache__, nested .git) must fail with zero PNG writes
        for tag, rel_extra in (
            ("surplus_lean_nested", "lean/ZcpCore/Extra.lean"),
            ("surplus_lean_root", "Extra.lean"),
            ("surplus_lean_upper", "lean/Extra.LEAN"),
            ("surplus_lean_pycache", "lean/ZcpCore/__pycache__/Extra.lean"),
            ("surplus_lean_nested_git", "lean/ZcpCore/.git/Extra.lean"),
        ):
            bad_repo = td_path / f"bad_{tag}"
            va._copy_repo_for_selftest(repo_root, bad_repo)
            extra_p = bad_repo / rel_extra
            extra_p.parent.mkdir(parents=True, exist_ok=True)
            extra_p.write_bytes(b"axiom extra : False\n")
            bad_out = td_path / f"out_{tag}"
            bad_out.mkdir(parents=True, exist_ok=True)
            s1_path = bad_out / FIG1_NAME
            s2_path = bad_out / FIG2_NAME
            s1_path.write_bytes(sentinel1)
            s2_path.write_bytes(sentinel2)
            proc = subprocess.run(
                va.python_subprocess_cmd(script_path, str(bad_repo), "--output-dir", str(bad_out)),
                capture_output=True,
                env=va.subprocess_env(),
            )
            va._require(proc.returncode != 0, f"SELFTEST FAILED: {tag} unexpectedly succeeded!")
            va._require(s1_path.read_bytes() == sentinel1, f"SELFTEST FAILED: {tag} overwrote fig1 PNG!")
            va._require(s2_path.read_bytes() == sentinel2, f"SELFTEST FAILED: {tag} overwrote fig2 PNG!")

        # 3c. Fake root .git/Extra.lean with empty HEAD and symlinked HEAD must fail with zero PNG writes
        for head_kind in ("no_head", "empty_head", "symlink_head"):
            bad_repo = td_path / f"bad_git_{head_kind}"
            va._copy_repo_for_selftest(repo_root, bad_repo)
            gdir = bad_repo / ".git"
            gdir.mkdir()
            (gdir / "Extra.lean").write_bytes(b"axiom extra : False\n")
            if head_kind == "empty_head":
                (gdir / "HEAD").write_bytes(b"")
            elif head_kind == "symlink_head":
                (gdir / "HEAD").symlink_to(bad_repo / "README.md")
            bad_out = td_path / f"out_git_{head_kind}"
            bad_out.mkdir(parents=True, exist_ok=True)
            s1_path = bad_out / FIG1_NAME
            s2_path = bad_out / FIG2_NAME
            s1_path.write_bytes(sentinel1)
            s2_path.write_bytes(sentinel2)
            proc = subprocess.run(
                va.python_subprocess_cmd(script_path, str(bad_repo), "--output-dir", str(bad_out)),
                capture_output=True,
                env=va.subprocess_env(),
            )
            va._require(proc.returncode != 0, f"SELFTEST FAILED: git_{head_kind} unexpectedly succeeded!")
            va._require(s1_path.read_bytes() == sentinel1, f"SELFTEST FAILED: git_{head_kind} overwrote fig1 PNG!")
            va._require(s2_path.read_bytes() == sentinel2, f"SELFTEST FAILED: git_{head_kind} overwrote fig2 PNG!")

    print("[PASS] make_figures.py --selftest passed (baseline + staged render + 14/14 zero-write hostile controls).")


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Publication PNG figure generator with strict preflight validation.")
    parser.add_argument("repo_pos", nargs="?", default=None, help="Optional repository root path.")
    parser.add_argument("--repo-root", dest="repo_opt", default=None, help="Repository root path.")
    parser.add_argument("--output-dir", default=None, help="Optional output directory for PNGs.")
    parser.add_argument("--check-only", action="store_true", help="Run full preflight and SVG validation with zero writes.")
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
        return
    out_dir = pathlib.Path(args.output_dir) if args.output_dir is not None else None
    generate_figures(root, output_dir=out_dir, check_only=args.check_only, verbose=True)


if __name__ == "__main__":
    main()
