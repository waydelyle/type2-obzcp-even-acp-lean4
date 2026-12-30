#!/usr/bin/env python3
"""
Standalone zero-dependency integer verifier for:
  1. All 43 master optimal Type-II OB-ZCPs (data/all_witnesses_3_to_113.jsonl)
  2. All 7 newly constructed optimal Type-II OB-ZCPs and seeds
     (data/new_7_open_witnesses.jsonl, data/new_7_open_seeds.jsonl)
  3. Full template exclusion audit (2G +/- 1, G +/- 1, G - 3, G + 3, 2G + 3, 2^m + 3, 2^m + 7)
  4. All 2 headline KLT Q4.6 even ACPs (data/even_acp_48_56.jsonl: M = 48, 56)
     plus all 6 smaller bridge even ACPs (M = 8, 12, 16, 20, 24, 28)
  5. Tabular index data/records.csv (strict CRLF + full cross-consistency)
  6. Closed-schema .zenodo.json validation (including ISO 7064 MOD 11-2 ORCID check)
  7. Pure Init-only Lean 4.36.0 sources, axiom hygiene, and bit-for-bit witness alignment
  8. Prose, PNG figure structure, pinned immutable SHA-256 digests, and SHA256SUMS manifest
"""

import argparse
import copy
import csv
import hashlib
import json
import math
import os
import pathlib
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import zlib

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent

FORBIDDEN_LINE_CONTROLS = (
    "\x00",
    "\x0b",
    "\x0c",
    "\x1c",
    "\x1d",
    "\x1e",
    "\x85",
    "\u2028",
    "\u2029",
)

EXPECTED_MASTER_NS = tuple(
    list(range(3, 70, 2)) + [73, 79, 81, 95, 97, 103, 105, 111, 113]
)
EXPECTED_MISSING_NS = [71, 75, 77, 83, 85, 87, 89, 91, 93, 99, 101, 107, 109]
EXPECTED_NEW7_NS = [67, 69, 73, 95, 97, 111, 113]
EXPECTED_NEW7_MS = [33, 34, 36, 47, 48, 55, 56]
EXPECTED_EARLIER_NS = {55, 57, 59, 61}

EXPECTED_ZENODO = {
    "title": (
        "Optimal Odd-Length Type-II Binary Z-Complementary Pairs (N = 67 to 113), "
        "Equal-Length Even Almost-Complementary Pairs (M = 48, 56), and a Pure "
        "Init-Only Lean 4.36.0 Formalization"
    ),
    "upload_type": "dataset",
    "description": (
        "Verified dataset, mathematical manuscript, standalone verification suite, "
        "and pure Init-only Lean 4.36.0 formalization (137 public theorems, zero "
        "Mathlib, zero sorry, zero native_decide, standard axioms only) covering "
        "seven newly constructed optimal odd-length Type-II binary Z-complementary "
        "pairs (N = 67, 69, 73, 95, 97, 111, 113) alongside four earlier-stage "
        "consolidated witnesses (N = 55, 57, 59, 61) extending the continuous "
        "optimal run to N = 3..69 (43 verified odd lengths through N = 113), "
        "equal-length even almost-complementary pairs for Katz-Lee-Trunov Question "
        "4.6 (bridge covering M = 8, 12, 16, 20, 24, 28, 48, 56), exhaustive "
        "N = 3..15 non-concatenation class counts, a deduplicated "
        "Borwein-Ferguson literal 3-entry deletion audit (678.1B distinct pairs at "
        "L >= 40), and supporting periodic Golay pair ordinary-multiplier "
        "restrictions."
    ),
    "creators": [
        {
            "name": "Lyle, Wayde",
            "affiliation": "Independent (Isle of Man)",
            "orcid": "0009-0002-3379-4540",
        }
    ],
    "license": "MIT",
    "version": "v1.0.1",
    "keywords": [
        "Z-complementary pairs",
        "Type-II OB-ZCP",
        "almost-complementary pairs",
        "Turyn sequences",
        "Golay pairs",
        "Lean 4",
        "aperiodic autocorrelation",
    ],
}

EXPECTED_CSV_HEADER = ["N", "m", "Z", "status", "method", "lean_theorem", "notes"]
ALLOWED_CSV_STATUSES = {
    "prior_art",
    "earlier_stage_first_published",
    "new_optimal",
}
ALLOWED_CSV_METHODS = {
    "direct_search_earlier_stage",
    "gap2_doubling_turyn",
    "golay_neighbor_2G_pm_1",
    "golay_neighbor_or_published",
    "published_gu_klt",
    "single_defect_extension_turyn",
    "spectral_half_word",
}

EXPECTED_LEAN_MODULES = {
    "ZcpCore.lean": (67, 0),
    "ZcpTheorems.lean": (22, 7),
    "ZcpObstructions.lean": (15, 3),
    "ZcpWitnesses.lean": (33, 0),
}

EXPECTED_LEAN_REQUIRED_THEOREMS = {
    "concat_optimal_typeII_obzcp",
    "gap2_doubling",
    "single_defect_extension",
    "gap2_to_single_defect_even_acp",
    "n5_zopt_is_sym_concat",
    "obzcp55_valid",
    "obzcp57_valid",
    "obzcp59_valid",
    "obzcp61_valid",
    "obzcp67_valid",
    "obzcp69_valid",
    "obzcp73_valid",
    "obzcp95_valid",
    "obzcp97_valid",
    "obzcp111_valid",
    "obzcp113_valid",
    "even_acp48_valid",
    "even_acp56_valid",
    "nonconcat_N7_certified",
    "nonconcat_N9_certified",
    "nonconcat_N15_certified",
    "nonconcat_N17_certified",
}

EXPECTED_LEAN_LITERAL_DEFS = {
    "seed27_x",
    "seed27_y",
    "seed28_x",
    "seed28_y",
    "seed29_x",
    "seed29_y",
    "seed30_x",
    "seed30_y",
    "seed33_x",
    "seed33_y",
    "seed34_x",
    "seed34_y",
    "seed36_x",
    "seed36_y",
    "gap2_23_x",
    "gap2_23_y",
    "gap2_27_x",
    "gap2_27_y",
    "g2_a",
    "g2_b",
    "g4_a",
    "g4_b",
}

FORBIDDEN_LEAN_TOKENS = (
    "axiom",
    "sorry",
    "sorryAx",
    "admit",
    "native_decide",
    "unsafe",
    "implemented_by",
    "extern",
    "csimp",
    "partial",
    "opaque",
    "Mathlib",
    "skipKernelTC",
)

BRIDGE_SMALL_SEEDS = (
    (3, "+--", "+-+++"),
    (5, "+--++", "+-+----"),
    (7, "+---+--", "+-+--++++"),
    (9, "+++--++-+", "+++++--+-+-"),
    (11, "+++---+--+-", "+++++--++-+-+"),
    (13, "+-----++-+-++", "----+--++---+-+"),
)

PINNED_IMMUTABLE_SHA256 = {
    ".gitignore": "a765eaa88a36f61741726ffe4ac139b75c478a2781524e258113626c955c2452",
    "LICENSE": "87139eeaa93ec7b45b301588027b7eac36bbdf2a43389ce15e93724649624c5b",
    "README.md": "fe511032a2e5940bfdb27ce34258ff69e981fb68ab345fcffdab98a677408e73",
    "data/all_witnesses_3_to_113.jsonl": "7f80eafc0039eb500d71c8bff01e71616fc283f084961dda5d3b676830e7e7a2",
    "data/even_acp_48_56.jsonl": "e4f1556d2830921feb82db67fa2d697852d1875c55b4e5db53916e6e55f226bd",
    "data/new_7_open_seeds.jsonl": "ec5d09a8267df05364fe910a809a321d68bc2629fc6b5c948fb3859fef6e0c9b",
    "data/new_7_open_witnesses.jsonl": "e9f6ede74e7423196433c0f6f9c0a95f2b3f724d94e193383fd32b1b5aec5762",
    "data/records.csv": "96e196fedf86faed66a633bb79d25715cc74146f355eda16dc3471047bad11ce",
    "data/sources.md": "97d516bd5f2534784befcb6066cab9a4bf5f832faef5385ef2e3958426f20520",
    "figures/fig1_obzcp_coverage_landscape.png": "f65f8c46bd20442613b365b13e22e21cbf34d0f0779f0c872e36f6a131601b23",
    "figures/fig2_autocorrelation_and_nonconcat.png": "1fadd3b6a7160d149da3239fae8497773b479e23f3225fd337efcda16bd8dad3",
    "lean/ZcpCore.lean": "6fb6d20b16b55a2c4a0f20588cfc8bd826e56de819577bb7119c135dadb1ed47",
    "lean/ZcpObstructions.lean": "72bcf709f3ab34b3d7ba22b4f8c23112a8230d066de5d93fd757660d1f177d88",
    "lean/ZcpTheorems.lean": "5d033627749db0dfdbab9793a0c7afcbe3ac64dad3a9b2abea9bcf399ce4e96b",
    "lean/ZcpWitnesses.lean": "ec50936f63a1410638d2e45a49c5cd4f5e34315e7ab92bd0a3ff8eca2d913a10",
    "lean/build.sh": "94135f9c5dab2efcaac85d78085604d5eec37d6c53a0945ee8e027a1a88b3c45",
    "lean/lakefile.toml": "2ffdf44e9a6e95f3262a4038397fb99ba0d131a1d8eaa28bde69f9f69cb4104e",
    "lean/lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "paper/MANUSCRIPT.md": "2a77390253d2aed90ada78a7cdfd9edf9e7c03d1fa627554af52ed0dcfe8511f",
    "paper/MULTIPLIERS.md": "d3e4f9372737e5082dce5e07841f1d487a1f028dba72a70f7528fae961bb1155",
}

EXPECTED_MANIFEST_FILES = tuple(
    sorted(
        list(PINNED_IMMUTABLE_SHA256.keys())
        + [
            ".zenodo.json",
            "figures/make_figures.py",
            "verification/negative_controls.py",
            "verification/verify_all.py",
            "verification/verify_nonconcat_census.py",
        ]
    )
)


def _require(cond: object, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def python_subprocess_cmd(*args: str) -> list[str]:
    """Build a child Python command propagating -B and -O/-OO flags."""
    cmd = [sys.executable]
    if sys.flags.dont_write_bytecode:
        cmd.append("-B")
    if sys.flags.optimize >= 2:
        cmd.append("-OO")
    elif sys.flags.optimize == 1:
        cmd.append("-O")
    cmd.extend(args)
    return cmd


def subprocess_env() -> dict[str, str]:
    env = dict(os.environ)
    if sys.flags.dont_write_bytecode:
        env["PYTHONDONTWRITEBYTECODE"] = "1"
    return env


def resolve_repo_root(path_arg: str | None) -> pathlib.Path:
    """Resolve CLI repo root path, honoring symlinks and case aliases."""
    target = REPO_ROOT if path_arg is None else pathlib.Path(path_arg)
    try:
        resolved = target.resolve(strict=True)
    except OSError as exc:
        raise ValueError(f"Repository path does not exist: {target}") from exc
    _require(resolved.is_dir(), f"Repository root is not a directory: {resolved}")
    return resolved


def _verify_exact_relative_path(root: pathlib.Path, rel_posix: str) -> pathlib.Path:
    """Verify exact case-sensitive path components within root (important on case-insensitive FS)."""
    _require(bool(rel_posix) and not rel_posix.startswith("/"), f"Invalid relative path: {rel_posix!r}")
    parts = rel_posix.split("/")
    cur = root
    for idx, part in enumerate(parts):
        _require(part not in ("", ".", ".."), f"Disallowed path component in {rel_posix!r}")
        try:
            entries = os.listdir(cur)
        except OSError as exc:
            raise ValueError(f"Cannot list directory {cur}: {exc}") from exc
        _require(part in entries, f"Missing exact-case entry {part!r} in {cur} (for {rel_posix!r})")
        nxt = cur / part
        _require(not nxt.is_symlink(), f"Unexpected symlink inside repository: {rel_posix!r}")
        if idx < len(parts) - 1:
            _require(nxt.is_dir(), f"Expected directory component for {rel_posix!r}: {nxt}")
        else:
            _require(nxt.is_file(), f"Expected regular file for {rel_posix!r}: {nxt}")
        cur = nxt
    return cur


def _check_no_surrogates_or_nul(text: str, label: str) -> None:
    for idx, ch in enumerate(text):
        code = ord(ch)
        _require(code != 0, f"{label}: contains NUL byte at index {idx}")
        _require(
            not (0xD800 <= code <= 0xDFFF),
            f"{label}: contains unpaired UTF-16 surrogate U+{code:04X} at index {idx}",
        )


def decode_strict_bytes(raw: bytes, label: str, newline_mode: str = "lf") -> str:
    """Decode raw UTF-8 bytes strictly, rejecting BOM, NUL, line controls, and surrogates."""
    _require(newline_mode in ("lf", "crlf"), f"{label}: unsupported newline_mode {newline_mode!r}")
    _require(not raw.startswith(b"\xef\xbb\xbf"), f"{label}: UTF-8 BOM is forbidden")
    _require(b"\x00" not in raw, f"{label}: raw NUL byte is forbidden")
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise ValueError(f"{label}: invalid UTF-8 bytes: {exc}") from exc
    _require("\ufeff" not in text, f"{label}: U+FEFF BOM character is forbidden")
    _check_no_surrogates_or_nul(text, label)
    for ctrl in FORBIDDEN_LINE_CONTROLS:
        _require(ctrl not in text, f"{label}: forbidden control/separator U+{ord(ctrl):04X}")
    if newline_mode == "lf":
        _require("\r" not in text, f"{label}: CR (\\r) is forbidden in LF-only file")
    else:
        _require(bool(text), f"{label}: CRLF file must not be empty")
        _require(text.endswith("\r\n"), f"{label}: CRLF file must end with \\r\\n")
        crlf_count = text.count("\r\n")
        _require(text.count("\r") == crlf_count, f"{label}: bare CR (\\r) found in CRLF file")
        _require(text.count("\n") == crlf_count, f"{label}: bare LF (\\n) found in CRLF file")
    return text


def read_strict_text(path: pathlib.Path, newline_mode: str = "lf") -> str:
    """Read raw bytes and decode strictly without universal newline translation."""
    _require(path.is_file(), f"Missing file: {path}")
    return decode_strict_bytes(path.read_bytes(), str(path), newline_mode=newline_mode)


def split_strict_lines(text: str, label: str, newline_mode: str = "lf", require_trailing: bool = True) -> list[str]:
    """Split lines explicitly without str.splitlines()."""
    if newline_mode == "lf":
        if require_trailing:
            _require(text.endswith("\n"), f"{label}: missing trailing LF")
            return text[:-1].split("\n")
        if text == "":
            return []
        return text[:-1].split("\n") if text.endswith("\n") else text.split("\n")
    _require(text.endswith("\r\n"), f"{label}: missing trailing CRLF")
    return text[:-2].split("\r\n")


def _strict_parse_constant(token: str):
    raise ValueError(f"Disallowed JSON constant: {token!r}")


def _strict_parse_int(token: str) -> int:
    _require(token != "-0", "Disallowed JSON integer token '-0'")
    return int(token)


def _strict_parse_float(token: str) -> float:
    val = float(token)
    _require(math.isfinite(val), f"JSON float overflow/non-finite: {token!r}")
    _require(
        not (val == 0.0 and math.copysign(1.0, val) < 0.0),
        f"Disallowed JSON negative zero float: {token!r}",
    )
    if val == 0.0:
        mantissa = token.lstrip("+-").split("e")[0].split("E")[0]
        _require(
            not any(ch in "123456789" for ch in mantissa),
            f"JSON float underflow to zero: {token!r}",
        )
    return val


def _strict_object_pairs_hook(pairs):
    obj = {}
    for k, v in pairs:
        _require(type(k) is str, f"JSON object key must be str, got {type(k).__name__}")
        _check_no_surrogates_or_nul(k, "JSON object key")
        _require(k not in obj, f"Duplicate decoded JSON object key: {k!r}")
        obj[k] = v
    return obj


def _validate_json_tree(node, label: str = "JSON") -> None:
    if node is None or type(node) is bool or type(node) is int:
        return
    if type(node) is float:
        _require(math.isfinite(node), f"{label}: non-finite float {node!r}")
        _require(
            not (node == 0.0 and math.copysign(1.0, node) < 0.0),
            f"{label}: negative zero float",
        )
        return
    if type(node) is str:
        _check_no_surrogates_or_nul(node, label)
        return
    if type(node) is list:
        for idx, item in enumerate(node):
            _validate_json_tree(item, f"{label}[{idx}]")
        return
    if type(node) is dict:
        for k, v in node.items():
            _require(type(k) is str, f"{label}: non-string dict key {k!r}")
            _check_no_surrogates_or_nul(k, f"{label} key")
            _validate_json_tree(v, f"{label}.{k}")
        return
    raise ValueError(f"{label}: unsupported JSON value type {type(node).__name__}")


def strict_json_loads(text: str, label: str = "JSON"):
    """Single shared strict JSON parser used across all scripts."""
    _require(type(text) is str, f"{label}: expected str")
    _check_no_surrogates_or_nul(text, label)
    try:
        obj = json.loads(
            text,
            parse_constant=_strict_parse_constant,
            parse_float=_strict_parse_float,
            parse_int=_strict_parse_int,
            object_pairs_hook=_strict_object_pairs_hook,
        )
    except ValueError:
        raise
    except Exception as exc:
        raise ValueError(f"{label}: JSON parse error: {exc}") from exc
    _validate_json_tree(obj, label)
    return obj


def strict_json_dumps(obj, **kwargs) -> str:
    """Single shared strict JSON serializer with allow_nan=False."""
    if "allow_nan" in kwargs:
        _require(kwargs["allow_nan"] is False, "allow_nan must be False")
        kwargs = dict(kwargs)
        kwargs.pop("allow_nan")
    _validate_json_tree(obj, "JSON dumps")
    return json.dumps(obj, allow_nan=False, **kwargs)


def read_strict_json_file(path: pathlib.Path):
    text = read_strict_text(path, newline_mode="lf")
    _require(text.endswith("\n"), f"{path}: missing trailing LF")
    return strict_json_loads(text, label=str(path))


def read_strict_jsonl(path: pathlib.Path) -> list[dict]:
    text = read_strict_text(path, newline_mode="lf")
    lines = split_strict_lines(text, str(path), newline_mode="lf", require_trailing=True)
    _require(len(lines) > 0, f"{path}: empty JSONL file")
    rows = []
    for idx, line in enumerate(lines, start=1):
        _require(bool(line) and line == line.strip(), f"{path}:{idx}: blank or whitespace-padded JSONL line")
        obj = strict_json_loads(line, label=f"{path}:{idx}")
        _require(type(obj) is dict, f"{path}:{idx}: expected JSON object, got {type(obj).__name__}")
        rows.append(obj)
    return rows


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def parse_seq(s: str) -> list[int]:
    _require(type(s) is str and bool(s) and all(c in "+-" for c in s), f"Non-binary sequence string: {s!r}")
    return [1 if c == "+" else -1 for c in s]


def fmt_seq(seq) -> str:
    _require(all(type(x) is int and x in (-1, 1) for x in seq), "Non-binary sequence entry in fmt_seq")
    return "".join("+" if x == 1 else "-" for x in seq)


def neg_seq(seq) -> list[int]:
    return [-x for x in seq]


def rev_seq(seq) -> list[int]:
    return list(reversed(seq))


def alt_seq(seq) -> list[int]:
    return [x if (i % 2 == 0) else -x for i, x in enumerate(seq)]


def aacf(seq, u: int) -> int:
    return sum(seq[i] * seq[i + u] for i in range(len(seq) - u))


def aacf_sum(a, b) -> list[int]:
    n = len(a)
    _require(len(b) == n, "Mismatched sequence lengths")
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


def _all_binary_ints(seq) -> bool:
    return all(type(x) is int and x in (-1, 1) for x in seq)


def verify_optimal_obzcp(a, b) -> tuple[bool, str]:
    n = len(a)
    if n != len(b) or n < 3 or n % 2 == 0:
        return False, f"Invalid odd equal length: ({len(a)}, {len(b)})"
    if not _all_binary_ints(a) or not _all_binary_ints(b):
        return False, "Non-binary entry"
    m = (n - 1) // 2
    cs = aacf_sum(a, b)
    if cs[0] != 2 * n:
        return False, f"C(0)={cs[0]} != {2 * n}"
    for u in range(1, m + 1):
        if abs(cs[u]) != 2:
            return False, f"Out-of-zone lag u={u}: C(u)={cs[u]} not in {{-2, +2}}"
    for u in range(m + 1, n):
        if cs[u] != 0:
            return False, f"ZCZ violation at u={u}: C(u)={cs[u]} != 0"
    return True, "OK"


def verify_uneven_seed(x, y) -> tuple[bool, str]:
    m = len(x)
    if m < 1 or len(y) != m + 1:
        return False, f"Invalid seed lengths: ({len(x)}, {len(y)})"
    if not _all_binary_ints(x) or not _all_binary_ints(y):
        return False, "Non-binary seed entry"
    for u in range(1, m + 1):
        val = aacf(x, u) + aacf(y, u)
        if abs(val) != 1:
            return False, f"Seed lag u={u}: R_x(u)+R_y(u)={val} not in {{-1, +1}}"
    return True, "OK"


def verify_even_acp(p, q, expected_d=None, expected_val=None) -> tuple[bool, str]:
    M = len(p)
    if M != len(q) or M < 2 or M % 2 != 0:
        return False, f"Invalid even equal length: ({len(p)}, {len(q)})"
    if not _all_binary_ints(p) or not _all_binary_ints(q):
        return False, "Non-binary entry"
    cs = aacf_sum(p, q)
    if cs[0] != 2 * M:
        return False, f"C(0)={cs[0]} != {2 * M}"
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


def verify_gap2(x, y) -> tuple[bool, str]:
    m = len(x)
    if m < 1 or len(y) != m + 2:
        return False, f"Invalid gap-2 lengths: ({len(x)}, {len(y)})"
    if not _all_binary_ints(x) or not _all_binary_ints(y):
        return False, "Non-binary entry"
    for u in range(1, m + 1):
        val = aacf(x, u) + aacf(y, u)
        if val != 0:
            return False, f"Gap-2 lag u={u}: sum={val} != 0"
    return True, "OK"


def verify_golay_pair(a, b) -> tuple[bool, str]:
    n = len(a)
    if n < 1 or len(b) != n:
        return False, f"Invalid Golay lengths: ({len(a)}, {len(b)})"
    if not _all_binary_ints(a) or not _all_binary_ints(b):
        return False, "Non-binary Golay entry"
    cs = aacf_sum(a, b)
    if cs[0] != 2 * n:
        return False, f"Golay C(0)={cs[0]} != {2 * n}"
    for u in range(1, n):
        if cs[u] != 0:
            return False, f"Golay lag u={u}: C(u)={cs[u]} != 0"
    return True, "OK"


def verify_orcid_checksum(orcid: str) -> bool:
    """Validate ORCID format and ISO 7064 MOD 11-2 check digit."""
    if type(orcid) is not str:
        return False
    if not re.fullmatch(r"\d{4}-\d{4}-\d{4}-\d{3}[\dX]", orcid):
        return False
    digits = orcid.replace("-", "")
    total = 0
    for ch in digits[:15]:
        total = (total + int(ch)) * 2
    remainder = total % 11
    result = (12 - remainder) % 11
    expected = "X" if result == 10 else str(result)
    return digits[15] == expected


def validate_zenodo_metadata(meta) -> None:
    """Closed-schema validation of .zenodo.json metadata."""
    _require(type(meta) is dict, ".zenodo.json root must be a JSON object")
    expected_keys = set(EXPECTED_ZENODO.keys())
    actual_keys = set(meta.keys())
    _require(
        actual_keys == expected_keys,
        f".zenodo.json keys mismatch: got {sorted(actual_keys)}, expected {sorted(expected_keys)}",
    )
    for field in ("title", "upload_type", "description", "license", "version"):
        _require(type(meta[field]) is str, f".zenodo.json {field} must be str")
        _require(
            meta[field] == EXPECTED_ZENODO[field],
            f".zenodo.json {field} mismatch: got {meta[field]!r}",
        )
    keywords = meta["keywords"]
    _require(type(keywords) is list, ".zenodo.json keywords must be a list")
    _require(all(type(k) is str for k in keywords), ".zenodo.json keywords must all be str")
    _require(keywords == EXPECTED_ZENODO["keywords"], f".zenodo.json keywords mismatch: {keywords!r}")

    creators = meta["creators"]
    _require(type(creators) is list and len(creators) == 1, ".zenodo.json creators must have exactly 1 entry")
    creator = creators[0]
    _require(type(creator) is dict, ".zenodo.json creator must be a JSON object")
    expected_creator = EXPECTED_ZENODO["creators"][0]
    _require(
        set(creator.keys()) == set(expected_creator.keys()),
        f".zenodo.json creator keys mismatch: {sorted(creator.keys())}",
    )
    for field in ("name", "affiliation", "orcid"):
        _require(type(creator[field]) is str, f".zenodo.json creator.{field} must be str")
    _require(
        verify_orcid_checksum(creator["orcid"]),
        f".zenodo.json invalid ORCID ISO 7064 MOD 11-2 checksum: {creator['orcid']!r}",
    )
    _require(creator == expected_creator, f".zenodo.json creator mismatch: {creator!r}")


def strip_lean_comments_and_strings(text: str, label: str = "Lean") -> str:
    """Character-level Lean 4 lexer stripping nested block comments, line comments, and strings."""
    out = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if in_str:
            if ch == "\\":
                _require(i + 1 < n, f"{label}: trailing backslash in string literal")
                out.append("  ")
                i += 2
            elif ch == '"':
                in_str = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                raise ValueError(f"{label}: unclosed string literal before newline")
            else:
                out.append(" ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        elif ch == '"':
            if i >= 2 and text[i - 1] == "!" and text[i - 2] in ("s", "m", "f"):
                raise ValueError(f"{label}: Lean interpolated string literal {text[i - 2:i + 1]} is forbidden")
            in_str = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1
    _require(depth == 0, f"{label}: unclosed block comment")
    _require(not in_str, f"{label}: unclosed string literal")
    return "".join(out)


def parse_lean_list_defs(path: pathlib.Path) -> dict[str, list[int]]:
    """Strictly parse literal `def <name> : List Int := [...]` definitions from stripped Lean code."""
    text = read_strict_text(path, newline_mode="lf")
    stripped = strip_lean_comments_and_strings(text, label=str(path))
    defs: dict[str, list[int]] = {}
    pat = re.compile(r"\bdef\s+([A-Za-z0-9_]+)\s*:\s*List\s+Int\s*:=\s*\[([^\]]*)\]", re.S)
    for m in pat.finditer(stripped):
        name = m.group(1)
        _require(name not in defs, f"{path}: duplicate Lean List Int def {name!r}")
        raw_items = [tok.strip() for tok in m.group(2).split(",")]
        _require(all(bool(tok) for tok in raw_items), f"{path}: empty list element in {name!r}")
        vals = []
        for tok in raw_items:
            _require(re.fullmatch(r"-?[0-9]+", tok) is not None, f"{path}: invalid integer token {tok!r} in {name!r}")
            val = int(tok)
            _require(val in (-1, 1), f"{path}: non-binary entry {val} in {name!r}")
            vals.append(val)
        defs[name] = vals
    return defs


def validate_lean_sources(repo_root: pathlib.Path) -> dict[str, list[int]]:
    """Validate all Lean 4.36.0 sources, toolchain, lakefile, axiom hygiene, and theorem counts."""
    lean_dir = repo_root / "lean"
    _require(lean_dir.is_dir() and not os.path.islink(lean_dir), f"Missing or symlinked lean directory: {lean_dir}")

    # Recursively verify exact Lean source inventory across the entire repository tree
    # in a single walk with ZERO directory exclusions: fatal on unreadable directories,
    # check symlinks and .lean directory names everywhere (including any .git or __pycache__).
    def _raise_walk_error(err: OSError) -> None:
        raise ValueError(f"Unreadable directory during Lean source inventory scan: {err}")

    expected_lean_rel_paths = sorted(f"lean/{fname}" for fname in EXPECTED_LEAN_MODULES.keys())
    found_lean_rel_paths: list[str] = []
    for dirpath, dirnames, filenames in os.walk(repo_root, followlinks=False, onerror=_raise_walk_error):
        cur_dir = pathlib.Path(dirpath)
        rel_dir = cur_dir.relative_to(repo_root)
        is_root_dir = str(rel_dir) == "."
        for dname in dirnames:
            dpath = cur_dir / dname
            drel = (rel_dir / dname).as_posix() if not is_root_dir else dname
            _require(not os.path.islink(dpath), f"Symlink directory forbidden inside repository: {drel}")
            _require(not dname.lower().endswith(".lean"), f"Directory with .lean suffix forbidden: {drel}")
        for fname in filenames:
            if fname.lower().endswith(".lean"):
                fpath = cur_dir / fname
                frel = (rel_dir / fname).as_posix() if not is_root_dir else fname
                _require(not os.path.islink(fpath), f"Symlink Lean source forbidden: {frel}")
                found_lean_rel_paths.append(frel)
    found_lean_rel_paths.sort()
    _require(
        found_lean_rel_paths == expected_lean_rel_paths,
        f"Unexpected Lean source inventory: got {found_lean_rel_paths}, expected {expected_lean_rel_paths}",
    )

    tc_path = _verify_exact_relative_path(repo_root, "lean/lean-toolchain")
    tc_text = read_strict_text(tc_path, newline_mode="lf")
    _require(tc_text == "leanprover/lean4:v4.36.0\n", f"Unexpected lean-toolchain: {tc_text!r}")

    lake_path = _verify_exact_relative_path(repo_root, "lean/lakefile.toml")
    lake_text = read_strict_text(lake_path, newline_mode="lf")
    _require("\u2014" not in lake_text and "\u2013" not in lake_text, "lean/lakefile.toml contains em/en dash")
    _require("require" not in lake_text and "mathlib" not in lake_text.lower(), "lean/lakefile.toml must be Init-only")
    for mod in ("ZcpCore", "ZcpTheorems", "ZcpObstructions", "ZcpWitnesses"):
        _require(f'name = "{mod}"' in lake_text, f"lean/lakefile.toml missing lean_lib {mod}")

    build_sh_path = _verify_exact_relative_path(repo_root, "lean/build.sh")
    build_sh_text = read_strict_text(build_sh_path, newline_mode="lf")
    _require("\u2014" not in build_sh_text and "\u2013" not in build_sh_text, "lean/build.sh contains em/en dash")

    all_public_theorems: set[str] = set()
    total_pub = 0
    total_priv = 0
    for fname, (exp_pub, exp_priv) in EXPECTED_LEAN_MODULES.items():
        fpath = _verify_exact_relative_path(repo_root, f"lean/{fname}")
        raw_text = read_strict_text(fpath, newline_mode="lf")
        _require(raw_text.endswith("\n"), f"lean/{fname}: missing trailing LF")
        _require("\u2014" not in raw_text and "\u2013" not in raw_text, f"lean/{fname}: contains em/en dash")
        stripped = strip_lean_comments_and_strings(raw_text, label=f"lean/{fname}")

        for tok in FORBIDDEN_LEAN_TOKENS:
            _require(
                re.search(r"\b" + re.escape(tok) + r"\b", stripped) is None,
                f"lean/{fname}: forbidden Lean token {tok!r} in code",
            )
        # Reject any axiom keyword regardless of visibility modifier or prefix
        _require(
            re.search(r"(?:^|\s)(?:private|scoped|local|protected|noncomputable)?\s*axiom\b", stripped) is None,
            f"lean/{fname}: forbidden axiom declaration",
        )

        pub_count = 0
        priv_count = 0
        for line in split_strict_lines(stripped, f"lean/{fname}", newline_mode="lf", require_trailing=True):
            mp = re.match(r"^\s*theorem\s+([A-Za-z0-9_']+)\b", line)
            if mp:
                name = mp.group(1)
                _require(name not in all_public_theorems, f"lean/{fname}: duplicate public theorem {name!r}")
                all_public_theorems.add(name)
                pub_count += 1
                continue
            mpr = re.match(r"^\s*private\s+theorem\s+([A-Za-z0-9_']+)\b", line)
            if mpr:
                priv_count += 1
                continue
            _require(
                re.match(r"^\s*(?:scoped|local|protected)\s+theorem\b", line) is None,
                f"lean/{fname}: unexpected theorem visibility modifier: {line.strip()!r}",
            )
        _require(pub_count == exp_pub, f"lean/{fname}: expected {exp_pub} public theorems, got {pub_count}")
        _require(priv_count == exp_priv, f"lean/{fname}: expected {exp_priv} private theorems, got {priv_count}")
        total_theorem_kw = len(re.findall(r"\btheorem\b", stripped))
        _require(
            total_theorem_kw == pub_count + priv_count,
            f"lean/{fname}: unexpected or multiline theorem keyword count ({total_theorem_kw} != {pub_count + priv_count})",
        )
        total_pub += pub_count
        total_priv += priv_count

    _require(total_pub == 137, f"Expected 137 total public Lean theorems, got {total_pub}")
    _require(total_priv == 10, f"Expected 10 total private Lean theorems, got {total_priv}")
    missing_req = sorted(EXPECTED_LEAN_REQUIRED_THEOREMS - all_public_theorems)
    _require(not missing_req, f"Missing required Lean theorems: {missing_req}")

    ldefs = parse_lean_list_defs(_verify_exact_relative_path(repo_root, "lean/ZcpWitnesses.lean"))
    _require(
        set(ldefs.keys()) == EXPECTED_LEAN_LITERAL_DEFS,
        f"Unexpected Lean witness defs: got {sorted(ldefs.keys())}",
    )
    ok_g2, msg_g2 = verify_golay_pair(ldefs["g2_a"], ldefs["g2_b"])
    _require(ok_g2 and len(ldefs["g2_a"]) == 2, f"Lean g2 Golay pair invalid: {msg_g2}")
    ok_g4, msg_g4 = verify_golay_pair(ldefs["g4_a"], ldefs["g4_b"])
    _require(ok_g4 and len(ldefs["g4_a"]) == 4, f"Lean g4 Golay pair invalid: {msg_g4}")
    return ldefs


def validate_records_csv(repo_root: pathlib.Path, by_n: dict[int, tuple[list[int], list[int]]]) -> None:
    """Strictly validate data/records.csv (CRLF, closed schema, full cross-consistency)."""
    csv_path = _verify_exact_relative_path(repo_root, "data/records.csv")
    text = read_strict_text(csv_path, newline_mode="crlf")
    _require("\u2014" not in text and "\u2013" not in text, "data/records.csv contains em/en dash")
    lines = split_strict_lines(text, str(csv_path), newline_mode="crlf", require_trailing=True)
    _require(len(lines) == 44, f"data/records.csv: expected 44 lines (header + 43 rows), got {len(lines)}")
    parsed_rows = list(csv.reader(lines))
    _require(len(parsed_rows) == 44, f"data/records.csv: CSV row count mismatch {len(parsed_rows)}")
    _require(parsed_rows[0] == EXPECTED_CSV_HEADER, f"data/records.csv: bad header {parsed_rows[0]!r}")

    seen_ns = []
    status_counts = {s: 0 for s in ALLOWED_CSV_STATUSES}
    for row_idx, row in enumerate(parsed_rows[1:], start=2):
        _require(len(row) == 7, f"data/records.csv:{row_idx}: expected 7 columns, got {len(row)}")
        n_s, m_s, z_s, status, method, lean_thm, notes = row
        for col_name, raw_int in (("N", n_s), ("m", m_s), ("Z", z_s)):
            _require(re.fullmatch(r"[1-9][0-9]*", raw_int) is not None, f"data/records.csv:{row_idx}: invalid int {col_name}={raw_int!r}")
        n_val, m_val, z_val = int(n_s), int(m_s), int(z_s)
        _require(n_val % 2 == 1 and m_val == (n_val - 1) // 2 and z_val == m_val + 1, f"data/records.csv:{row_idx}: inconsistent (N,m,Z)=({n_val},{m_val},{z_val})")
        _require(status in ALLOWED_CSV_STATUSES, f"data/records.csv:{row_idx}: invalid status {status!r}")
        _require(method in ALLOWED_CSV_METHODS, f"data/records.csv:{row_idx}: invalid method {method!r}")
        _require(bool(notes.strip()), f"data/records.csv:{row_idx}: empty notes")
        if n_val in EXPECTED_NEW7_NS:
            _require(status == "new_optimal", f"data/records.csv:{row_idx}: N={n_val} must have status new_optimal")
            _require(lean_thm == f"Zcp.obzcp{n_val}_valid", f"data/records.csv:{row_idx}: unexpected lean_theorem {lean_thm!r}")
        elif n_val in EXPECTED_EARLIER_NS:
            _require(status == "earlier_stage_first_published", f"data/records.csv:{row_idx}: N={n_val} must have status earlier_stage_first_published")
            _require(lean_thm == f"Zcp.obzcp{n_val}_valid", f"data/records.csv:{row_idx}: unexpected lean_theorem {lean_thm!r}")
        else:
            _require(status == "prior_art", f"data/records.csv:{row_idx}: N={n_val} must have status prior_art")
            _require(lean_thm in ("", "Zcp.golay_obzcp_left/right"), f"data/records.csv:{row_idx}: unexpected prior_art lean_theorem {lean_thm!r}")
        status_counts[status] += 1
        seen_ns.append(n_val)

    _require(tuple(seen_ns) == EXPECTED_MASTER_NS, f"data/records.csv: N list mismatch: {seen_ns}")
    _require(set(seen_ns) == set(by_n.keys()), "data/records.csv: N set diverges from master JSONL")
    _require(
        status_counts == {"prior_art": 32, "earlier_stage_first_published": 4, "new_optimal": 7},
        f"data/records.csv: unexpected status counts {status_counts}",
    )


def validate_png_bytes(data: bytes, label: str, max_bytes: int = 150 * 1024) -> tuple[int, int, int]:
    """Validate PNG signature, chunk layout, CRCs, dimensions, and byte budget."""
    _require(len(data) > 33, f"{label}: PNG too short ({len(data)} bytes)")
    _require(len(data) <= max_bytes, f"{label}: PNG exceeds {max_bytes} bytes ({len(data)} bytes)")
    _require(data[:8] == b"\x89PNG\r\n\x1a\n", f"{label}: invalid PNG signature")
    pos = 8
    seen_ihdr = False
    seen_idat = False
    seen_iend = False
    w = h = 0
    while pos < len(data):
        _require(pos + 12 <= len(data), f"{label}: truncated PNG chunk header at offset {pos}")
        length = struct.unpack(">I", data[pos : pos + 4])[0]
        ctype = data[pos + 4 : pos + 8]
        _require(pos + 12 + length <= len(data), f"{label}: truncated PNG chunk {ctype!r}")
        chunk = data[pos + 8 : pos + 8 + length]
        crc = struct.unpack(">I", data[pos + 8 + length : pos + 12 + length])[0]
        calc_crc = zlib.crc32(ctype + chunk) & 0xFFFFFFFF
        _require(crc == calc_crc, f"{label}: CRC mismatch in chunk {ctype!r}")
        pos += 12 + length
        if ctype == b"IHDR":
            _require(not seen_ihdr and length == 13, f"{label}: invalid IHDR")
            w, h, bd, ct, comp, flt, inter = struct.unpack(">IIBBBBB", chunk)
            _require(w > 0 and h > 0 and bd == 8 and ct in (2, 3, 6) and comp == 0 and flt == 0 and inter == 0, f"{label}: invalid IHDR fields")
            seen_ihdr = True
        elif ctype == b"IDAT":
            _require(seen_ihdr, f"{label}: IDAT before IHDR")
            seen_idat = True
        elif ctype == b"IEND":
            _require(length == 0, f"{label}: non-empty IEND")
            seen_iend = True
            _require(pos == len(data), f"{label}: trailing bytes after IEND")
            break
    _require(seen_ihdr and seen_idat and seen_iend, f"{label}: incomplete PNG chunk structure")
    return w, h, len(data)


def validate_prose_and_figures(repo_root: pathlib.Path) -> None:
    """Validate prose files (strict UTF-8 LF-only, markers, zero em/en dashes) and figure PNGs."""
    prose_markers = {
        "README.md": (
            "137 public theorems",
            "N = 67, 69, 73, 95, 97, 111, 113",
            "M = 48, 56",
            "SHA256SUMS",
        ),
        "paper/MANUSCRIPT.md": (
            "N = 67",
            "M = 48",
            "137",
            "Lyle",
        ),
        "paper/MULTIPLIERS.md": (
            "170",
            "178",
            "218",
        ),
        "data/sources.md": (
            "67",
            "71",
            "77",
            "101",
        ),
        "LICENSE": ("MIT License",),
        ".gitignore": (".lake/", "__pycache__/"),
    }
    for rel, markers in prose_markers.items():
        path = _verify_exact_relative_path(repo_root, rel)
        text = read_strict_text(path, newline_mode="lf")
        _require("\u2014" not in text and "\u2013" not in text, f"{rel}: contains em/en dash")
        for marker in markers:
            _require(marker in text, f"{rel}: missing expected content marker {marker!r}")

    for fig_rel in (
        "figures/fig1_obzcp_coverage_landscape.png",
        "figures/fig2_autocorrelation_and_nonconcat.png",
    ):
        fpath = _verify_exact_relative_path(repo_root, fig_rel)
        validate_png_bytes(fpath.read_bytes(), fig_rel, max_bytes=150 * 1024)


def validate_sha256sums_and_pinned(repo_root: pathlib.Path) -> None:
    """Validate pinned immutable SHA-256 digests and exact SHA256SUMS manifest coverage."""
    # 1. Verify all 20 pinned immutable shipped files first
    for rel, expected_digest in PINNED_IMMUTABLE_SHA256.items():
        fpath = _verify_exact_relative_path(repo_root, rel)
        actual_digest = sha256_file(fpath)
        _require(
            actual_digest == expected_digest,
            f"Pinned SHA-256 mismatch for {rel}: got {actual_digest}, expected {expected_digest}",
        )

    # 2. Parse and verify SHA256SUMS strictly
    manifest_path = _verify_exact_relative_path(repo_root, "SHA256SUMS")
    text = read_strict_text(manifest_path, newline_mode="lf")
    lines = split_strict_lines(text, str(manifest_path), newline_mode="lf", require_trailing=True)
    _require(
        len(lines) == len(EXPECTED_MANIFEST_FILES),
        f"SHA256SUMS: expected {len(EXPECTED_MANIFEST_FILES)} entries, got {len(lines)}",
    )
    entries: dict[str, str] = {}
    ordered_paths: list[str] = []
    for idx, line in enumerate(lines, start=1):
        m = re.fullmatch(r"([0-9a-f]{64})  ([^\s].*)", line)
        _require(m is not None, f"SHA256SUMS:{idx}: malformed manifest line {line!r}")
        digest, rel = m.group(1), m.group(2)
        _require(rel not in entries, f"SHA256SUMS:{idx}: duplicate path {rel!r}")
        entries[rel] = digest
        ordered_paths.append(rel)

    _require(
        tuple(ordered_paths) == EXPECTED_MANIFEST_FILES,
        f"SHA256SUMS: path list mismatch: got {ordered_paths}",
    )
    for rel, expected_digest in entries.items():
        fpath = _verify_exact_relative_path(repo_root, rel)
        actual_digest = sha256_file(fpath)
        _require(
            actual_digest == expected_digest,
            f"SHA256SUMS mismatch for {rel}: got {actual_digest}, manifest has {expected_digest}",
        )


def golay_numbers(limit: int) -> list[int]:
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


def verify_repo(repo_root: pathlib.Path | None = None, verbose: bool = True) -> dict:
    """Run complete mathematical, structural, metadata, Lean, prose, and digest verification."""
    root = REPO_ROOT if repo_root is None else resolve_repo_root(str(repo_root))
    data_dir = root / "data"
    _require(data_dir.is_dir(), f"Missing data directory: {data_dir}")

    # Reject surplus files in data/
    actual_data_files = sorted(os.listdir(data_dir))
    expected_data_files = [
        "all_witnesses_3_to_113.jsonl",
        "even_acp_48_56.jsonl",
        "new_7_open_seeds.jsonl",
        "new_7_open_witnesses.jsonl",
        "records.csv",
        "sources.md",
    ]
    _require(
        actual_data_files == expected_data_files,
        f"Unexpected files in data/: got {actual_data_files}, expected {expected_data_files}",
    )

    # 1. Master 43 OB-ZCPs
    master_rows = read_strict_jsonl(_verify_exact_relative_path(root, "data/all_witnesses_3_to_113.jsonl"))
    _require(len(master_rows) == 43, f"Expected 43 master witnesses, got {len(master_rows)}")

    seen_canon = set()
    by_n: dict[int, tuple[list[int], list[int]]] = {}
    master_row_by_n: dict[int, dict] = {}
    master_ns = []
    for idx, row in enumerate(master_rows, start=1):
        keys = set(row.keys())
        _require({"n", "Z", "A", "B"}.issubset(keys), f"Master row {idx}: missing required keys")
        extra_keys = keys - {"n", "Z", "A", "B", "method", "source"}
        _require(not extra_keys, f"Master row {idx}: unexpected extra keys {sorted(extra_keys)}")
        _require(not ("method" in row and "source" in row), f"Master row {idx}: both method and source present")
        for opt_key in ("method", "source"):
            if opt_key in row:
                _require(type(row[opt_key]) is str and bool(row[opt_key].strip()), f"Master row {idx}: invalid {opt_key}")
        n = row["n"]
        z = row["Z"]
        _require(type(n) is int and type(z) is int, f"Master row {idx}: n and Z must be exact int")
        _require(n not in by_n, f"Duplicate N={n} in master witnesses")
        a = parse_seq(row["A"])
        b = parse_seq(row["B"])
        _require(len(a) == n and len(b) == n and z == (n + 1) // 2, f"Master N={n}: inconsistent lengths/Z")
        ok, msg = verify_optimal_obzcp(a, b)
        _require(ok, f"Master N={n} failed: {msg}")
        canon = canonical_64(a, b)
        _require(canon not in seen_canon, f"Duplicate canonical class at N={n}")
        seen_canon.add(canon)
        by_n[n] = (a, b)
        master_row_by_n[n] = row
        master_ns.append(n)

    _require(tuple(master_ns) == EXPECTED_MASTER_NS, f"Master N sequence mismatch: {master_ns}")
    continuous_expected = list(range(3, 70, 2))
    _require(all(n in by_n for n in continuous_expected), "Continuous run N=3..69 broken")
    missing = [n for n in range(3, 114, 2) if n not in by_n]
    _require(missing == EXPECTED_MISSING_NS, f"Unexpected missing: {missing}")
    if verbose:
        print(
            f"[PASS] Master OB-ZCPs: {len(master_rows)}/43 verified, 0 canonical duplicates, "
            "continuous run N=3..69, 13 missing <= 113."
        )

    # 2. Seven new open OB-ZCPs & seeds
    new7 = read_strict_jsonl(_verify_exact_relative_path(root, "data/new_7_open_witnesses.jsonl"))
    seeds7 = read_strict_jsonl(_verify_exact_relative_path(root, "data/new_7_open_seeds.jsonl"))
    _require(len(new7) == 7, f"Expected 7 new open witnesses, got {len(new7)}")
    _require(len(seeds7) == 7, f"Expected 7 new open seeds, got {len(seeds7)}")
    _require([w.get("n") for w in new7] == EXPECTED_NEW7_NS, f"Unexpected new7 N list: {[w.get('n') for w in new7]}")
    _require([s.get("m") for s in seeds7] == EXPECTED_NEW7_MS, f"Unexpected seeds7 m list: {[s.get('m') for s in seeds7]}")

    for w, s in zip(new7, seeds7):
        _require(set(s.keys()) == {"m", "x", "y"}, f"Seed row keys mismatch: {sorted(s.keys())}")
        n = w["n"]
        m = s["m"]
        _require(type(n) is int and type(m) is int and n == 2 * m + 1, f"Mismatched n={n}, m={m}")
        _require(w == master_row_by_n[n], f"New witness row N={n} diverges from master row")
        x = parse_seq(s["x"])
        y = parse_seq(s["y"])
        _require(len(x) == m and len(y) == m + 1, f"Seed m={m} wrong lengths")
        ok_s, msg_s = verify_uneven_seed(x, y)
        _require(ok_s, f"Seed m={m} failed: {msg_s}")
        a_cat = x + y
        b_cat = x + neg_seq(y)
        a_w = parse_seq(w["A"])
        b_w = parse_seq(w["B"])
        _require(a_cat == a_w and b_cat == b_w, f"Concatenation mismatch at N={n}")
        _require(by_n[n] == (a_w, b_w), f"Master mismatch at N={n}")
        ok_w, msg_w = verify_optimal_obzcp(a_w, b_w)
        _require(ok_w, f"New witness N={n} failed: {msg_w}")
    if verbose:
        print("[PASS] New open OB-ZCPs: 7/7 verified (N = 67, 69, 73, 95, 97, 111, 113), 7/7 seeds match verbatim.")

    # 3. Template audit across ALL published templates
    gs = golay_numbers(500)
    two_g_pm1 = {2 * g - 1 for g in gs} | {2 * g + 1 for g in gs}
    g_pm1 = {g - 1 for g in gs if g >= 2} | {g + 1 for g in gs if g >= 2}
    chen_li = {2 * g - 3 for g in gs if g >= 2}
    g_plus_3 = {g + 3 for g in gs if g >= 2}
    two_g_plus_3 = {2 * g + 3 for g in gs if g >= 1}
    pow2_plus_3 = {(1 << k) + 3 for k in range(1, 10)}
    pow2_plus_7 = {(1 << k) + 7 for k in range(1, 10)}
    pow10_plus_1 = {10**k + 1 for k in range(1, 4)}

    for n in EXPECTED_NEW7_NS:
        _require(n not in two_g_pm1, f"{n} in 2G +/- 1")
        _require(n not in g_pm1, f"{n} in G +/- 1")
        _require(n not in chen_li, f"{n} in 2^a 10^b 26^c - 3 (a>=1)")
        _require(n not in pow2_plus_7, f"{n} in 2^m + 7")
        _require(n not in pow10_plus_1, f"{n} in 10^b + 1")
        if n == 67:
            _require(n in (g_plus_3 & two_g_plus_3 & pow2_plus_3), "Expected N=67 Z-optimal template hit")
        else:
            _require(n not in (g_plus_3 | two_g_plus_3 | pow2_plus_3), f"Unexpected template hit for {n}")
    if verbose:
        print("[PASS] Full published-template audit confirmed (only Z-optimal non-optimal hit at N=67).")

    # 4. Headline KLT Q4.6 even ACPs (M = 48, 56) + bridge lengths (M = 8, 12, 16, 20, 24, 28)
    acp_rows = read_strict_jsonl(_verify_exact_relative_path(root, "data/even_acp_48_56.jsonl"))
    _require(len(acp_rows) == 2, f"Expected 2 even ACP rows, got {len(acp_rows)}")
    _require([r.get("M") for r in acp_rows] == [48, 56], f"Unexpected even ACP M list: {[r.get('M') for r in acp_rows]}")
    acp_by_m: dict[int, tuple[list[int], list[int]]] = {}
    for r in acp_rows:
        _require(
            set(r.keys()) == {"M", "defect_lag", "defect_val", "P", "Q"},
            f"Even ACP row keys mismatch: {sorted(r.keys())}",
        )
        M = r["M"]
        d_lag = r["defect_lag"]
        d_val = r["defect_val"]
        _require(type(M) is int and type(d_lag) is int and type(d_val) is int, "Even ACP integer fields must be exact int")
        _require(d_lag == M // 2 and d_val == 2, f"Even ACP M={M}: unexpected defect ({d_lag}, {d_val})")
        p = parse_seq(r["P"])
        q = parse_seq(r["Q"])
        _require(len(p) == M and len(q) == M, f"Even ACP M={M}: wrong sequence lengths")
        ok, msg = verify_even_acp(p, q, expected_d=d_lag, expected_val=d_val)
        _require(ok, f"Even ACP M={M} failed: {msg}")
        acp_by_m[M] = (p, q)
    if verbose:
        print("[PASS] Headline KLT Q4.6 even ACPs: 2/2 verified (M = 48 [d=24, +2], M = 56 [d=28, +2]).")

    for m, xs, ys in BRIDGE_SMALL_SEEDS:
        x, y = parse_seq(xs), parse_seq(ys)
        ok_g, msg_g = verify_gap2(x, y)
        _require(ok_g, f"Small gap-2 m={m} failed: {msg_g}")
        P = x + y
        Q = x + neg_seq(y)
        M = 2 * m + 2
        ok_a, msg_a = verify_even_acp(P, Q, expected_d=M // 2)
        _require(ok_a, f"Bridge even ACP M={M} failed: {msg_a}")
    if verbose:
        print("[PASS] Bridge KLT Q4.6 even ACPs M = 8, 12, 16, 20, 24, 28 (extending KLT at M=28): 6/6 verified.")

    # 5. CSV index validation
    validate_records_csv(root, by_n)
    if verbose:
        print("[PASS] Tabular index data/records.csv: strict CRLF + 43/43 rows cross-verified.")

    # 6. Closed-schema .zenodo.json validation
    zenodo_path = _verify_exact_relative_path(root, ".zenodo.json")
    zenodo_meta = read_strict_json_file(zenodo_path)
    validate_zenodo_metadata(zenodo_meta)
    if verbose:
        print("[PASS] Metadata .zenodo.json: closed schema + ORCID ISO 7064 MOD 11-2 checksum verified.")

    # 7. Lean 4.36.0 sources, hygiene, theorem counts, and bit-for-bit witness alignment
    ldefs = validate_lean_sources(root)
    for m, n in [(27, 55), (28, 57), (29, 59), (30, 61), (33, 67), (34, 69), (36, 73)]:
        x = ldefs[f"seed{m}_x"]
        y = ldefs[f"seed{m}_y"]
        ok_s, msg_s = verify_uneven_seed(x, y)
        _require(ok_s, f"Lean seed{m} failed: {msg_s}")
        _require(by_n[n] == (x + y, x + neg_seq(y)), f"Lean mismatch at N={n}")

    for m_g, s_ext, n_3, n_5, M_acp in [(23, -1, 95, 97, 48), (27, 1, 111, 113, 56)]:
        gx = ldefs[f"gap2_{m_g}_x"]
        gy = ldefs[f"gap2_{m_g}_y"]
        ok_g, msg_g = verify_gap2(gx, gy)
        _require(ok_g, f"Lean gap2_{m_g} failed: {msg_g}")
        sx3 = gx + gy[:-1]
        sy3 = gx + neg_seq(gy)
        _require(by_n[n_3] == (sx3 + sy3, sx3 + neg_seq(sy3)), f"Lean gap2 4m+3 mismatch at N={n_3}")
        P = gx + gy
        Q = gx + neg_seq(gy)
        _require(acp_by_m[M_acp] == (P, Q), f"Lean even ACP mismatch at M={M_acp}")
        sx5 = P
        sy5 = Q + [s_ext]
        _require(by_n[n_5] == (sx5 + sy5, sx5 + neg_seq(sy5)), f"Lean single-defect 4m+5 mismatch at N={n_5}")
    if verbose:
        print(
            "[PASS] Lean 4.36.0 sources: 137/137 public theorems, 0 forbidden tokens/axioms, "
            "bit-for-bit alignment across N=55..61, 67, 69, 73, 95, 97, 111, 113 and M=48, 56."
        )

    # 8. Prose, figure PNG structure, pinned SHA-256 digests, and SHA256SUMS manifest
    validate_prose_and_figures(root)
    validate_sha256sums_and_pinned(root)
    if verbose:
        print("[PASS] Prose, figure PNGs, 20 pinned immutable digests, and 25/25 SHA256SUMS entries verified.")
        print("ALL VERIFICATIONS PASSED.")

    return {
        "by_n": by_n,
        "new7": new7,
        "seeds7": seeds7,
        "acp_by_m": acp_by_m,
        "ldefs": ldefs,
        "zenodo": zenodo_meta,
    }


def _expect_raises(label: str, fn, *args, **kwargs) -> None:
    try:
        fn(*args, **kwargs)
    except ValueError:
        return
    raise ValueError(f"SELFTEST FAILED (expected ValueError): {label}")


def _copy_repo_for_selftest(src_root: pathlib.Path, dst_root: pathlib.Path) -> None:
    dst_root.mkdir(parents=True, exist_ok=True)
    for rel in list(EXPECTED_MANIFEST_FILES) + ["SHA256SUMS"]:
        src = src_root / rel
        dst = dst_root / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, dst)


def run_selftest(repo_root: pathlib.Path) -> None:
    """Pre-validate shipped baseline, then verify strict rejection of hostile inputs."""
    print("[SELFTEST] Pre-validating shipped baseline...")
    baseline = verify_repo(repo_root, verbose=False)
    _require(len(baseline["by_n"]) == 43, "Baseline did not yield 43 witnesses")

    # 1. Strict JSON parser hostile probes
    for label, payload in (
        ("json_nan", '{"x": NaN}'),
        ("json_inf", '{"x": Infinity}'),
        ("json_neg_inf", '{"x": -Infinity}'),
        ("json_neg_zero_int", '{"x": -0}'),
        ("json_neg_zero_float", '{"x": -0.0}'),
        ("json_float_overflow", '{"x": 1e309}'),
        ("json_float_underflow", '{"x": 1e-400}'),
        ("json_dup_key", '{"a": 1, "a": 2}'),
        ("json_dup_escaped_key", '{"a": 1, "\\u0061": 2}'),
        ("json_unpaired_surrogate", '{"s": "\\uD800"}'),
        ("json_decoded_nul", '{"s": "\\u0000"}'),
    ):
        _expect_raises(label, strict_json_loads, payload)
    _expect_raises("json_dumps_nan", strict_json_dumps, {"x": float("nan")})
    _expect_raises("json_dumps_allow_nan_true", strict_json_dumps, {"x": 1}, allow_nan=True)

    # 2. Strict raw-byte UTF-8 decoder hostile probes
    for label, raw, mode in (
        ("utf8_bom", b"\xef\xbb\xbfhello\n", "lf"),
        ("utf8_nul", b"hel\x00lo\n", "lf"),
        ("utf8_cr_in_lf", b"hello\r\n", "lf"),
        ("utf8_vt", b"hello\x0bworld\n", "lf"),
        ("utf8_ff", b"hello\x0cworld\n", "lf"),
        ("utf8_fs", b"hello\x1cworld\n", "lf"),
        ("utf8_gs", b"hello\x1dworld\n", "lf"),
        ("utf8_rs", b"hello\x1eworld\n", "lf"),
        ("utf8_nel", "hello\x85world\n".encode("utf-8"), "lf"),
        ("utf8_ls", "hello\u2028world\n".encode("utf-8"), "lf"),
        ("utf8_ps", "hello\u2029world\n".encode("utf-8"), "lf"),
        ("utf8_invalid_seq", b"\xff\xfe\n", "lf"),
        ("crlf_bare_lf", b"a,b\n1,2\r\n", "crlf"),
        ("crlf_bare_cr", b"a,b\r1,2\r\n", "crlf"),
    ):
        _expect_raises(label, decode_strict_bytes, raw, label, mode)

    # 3. Closed-schema .zenodo.json hostile probes (using copy.deepcopy)
    base_z = baseline["zenodo"]
    bad_z = copy.deepcopy(base_z)
    bad_z["extra_field"] = "nope"
    _expect_raises("zenodo_extra_key", validate_zenodo_metadata, bad_z)

    bad_z = copy.deepcopy(base_z)
    bad_z["version"] = "v1.0.0"
    _expect_raises("zenodo_wrong_version", validate_zenodo_metadata, bad_z)

    bad_z = copy.deepcopy(base_z)
    bad_z["creators"][0]["orcid"] = "0009-0002-3379-4541"
    _expect_raises("zenodo_bad_orcid_checksum", validate_zenodo_metadata, bad_z)

    bad_z = copy.deepcopy(base_z)
    bad_z["creators"].append(copy.deepcopy(bad_z["creators"][0]))
    _expect_raises("zenodo_two_creators", validate_zenodo_metadata, bad_z)

    # 4. Lean nested-comment / private / scoped axiom hostile probes
    _expect_raises("lean_unclosed_comment", strip_lean_comments_and_strings, "/- /- inner -/")
    lean_hidden = strip_lean_comments_and_strings("/- /- nested -/ -/\nprivate axiom sneaky : False\n")
    _require("axiom" in lean_hidden, "Lean nested comment stripper failed to expose private axiom")

    # 5. Temporary repository mutation probes + subprocess flag propagation
    with tempfile.TemporaryDirectory(prefix="obzcp_verify_selftest_") as td:
        tmp_repo = pathlib.Path(td) / "repo"
        _copy_repo_for_selftest(repo_root, tmp_repo)
        # Verify clean copy passes via symlink too
        link_path = pathlib.Path(td) / "repo_symlink"
        link_path.symlink_to(tmp_repo)
        verify_repo(link_path, verbose=False)

        # Subprocess test with propagated -B and -O/-OO
        proc = subprocess.run(
            python_subprocess_cmd(str(pathlib.Path(__file__).resolve()), str(link_path)),
            capture_output=True,
            env=subprocess_env(),
        )
        _require(proc.returncode == 0, f"Subprocess verify_all failed on symlinked clean copy: {proc.stderr!r}")

        # Tamper prose README.md (even if SHA256SUMS is refreshed!)
        readme_p = tmp_repo / "README.md"
        orig_readme = readme_p.read_bytes()
        readme_p.write_bytes(orig_readme + b"tampered\n")
        _expect_raises("tampered_readme", verify_repo, tmp_repo, False)
        readme_p.write_bytes(orig_readme)

        # Inject private/scoped axiom, multiline theorem, interpolated string, and surplus Lean placements
        core_p = tmp_repo / "lean" / "ZcpCore.lean"
        orig_core = core_p.read_bytes()
        core_p.write_bytes(orig_core + b"\nprivate axiom bad_ax : False\n")
        _expect_raises("lean_private_axiom", validate_lean_sources, tmp_repo)
        core_p.write_bytes(orig_core + b"\nscoped axiom bad_scoped : False\n")
        _expect_raises("lean_scoped_axiom", validate_lean_sources, tmp_repo)
        core_p.write_bytes(orig_core + b"\ntheorem\n extra : True := by trivial\n")
        _expect_raises("lean_multiline_theorem", validate_lean_sources, tmp_repo)
        core_p.write_bytes(orig_core + b'\ndef test := s!"{(by sorry : Nat)}"\n')
        _expect_raises("lean_interp_string", validate_lean_sources, tmp_repo)
        core_p.write_bytes(orig_core)

        for tag, rel_extra in (
            ("lean_surplus_nested", "lean/ZcpCore/Extra.lean"),
            ("lean_surplus_root", "Extra.lean"),
            ("lean_surplus_upper", "lean/Extra.LEAN"),
            ("lean_surplus_pycache", "lean/ZcpCore/__pycache__/Extra.lean"),
            ("lean_surplus_nested_git", "lean/ZcpCore/.git/Extra.lean"),
        ):
            extra_p = tmp_repo / rel_extra
            extra_p.parent.mkdir(parents=True, exist_ok=True)
            extra_p.write_bytes(b"axiom extra : False\n")
            _expect_raises(tag, validate_lean_sources, tmp_repo)
            extra_p.unlink()
            cur_clean = extra_p.parent
            while cur_clean != tmp_repo and cur_clean != tmp_repo / "lean":
                try:
                    cur_clean.rmdir()
                except OSError:
                    break
                cur_clean = cur_clean.parent

        # Directory symlink named __pycache__ and unreadable nested dir must both fail
        ext_target = pathlib.Path(td) / "ext_dir"
        ext_target.mkdir()
        (ext_target / "Extra.lean").write_bytes(b"axiom extra : False\n")
        cache_link = tmp_repo / "lean" / "__pycache__"
        cache_link.symlink_to(ext_target)
        _expect_raises("lean_pycache_dir_symlink", validate_lean_sources, tmp_repo)
        cache_link.unlink()

        # Fake root .git/Extra.lean with no HEAD, empty HEAD, and symlinked HEAD must all fail
        git_dir = tmp_repo / ".git"
        git_dir.mkdir(exist_ok=True)
        (git_dir / "Extra.lean").write_bytes(b"axiom extra : False\n")
        _expect_raises("lean_root_git_no_head", validate_lean_sources, tmp_repo)
        (git_dir / "HEAD").write_bytes(b"")
        _expect_raises("lean_root_git_empty_head", validate_lean_sources, tmp_repo)
        (git_dir / "HEAD").unlink()
        (git_dir / "HEAD").symlink_to(tmp_repo / "README.md")
        _expect_raises("lean_root_git_symlink_head", validate_lean_sources, tmp_repo)
        shutil.rmtree(git_dir)

        if os.geteuid() != 0:
            for tag, sealed_rel in (
                ("lean_sealed_dir", "lean/ZcpCore/sealed"),
                ("lean_lake_sealed_dir", "lean/.lake/build/sealed"),
            ):
                sealed_dir = tmp_repo / sealed_rel
                sealed_dir.mkdir(parents=True, exist_ok=True)
                (sealed_dir / "Extra.lean").write_bytes(b"axiom extra : False\n")
                os.chmod(sealed_dir, 0o000)
                try:
                    _expect_raises(tag, validate_lean_sources, tmp_repo)
                finally:
                    os.chmod(sealed_dir, 0o700)
                    shutil.rmtree(tmp_repo / sealed_rel.split("/")[0] / sealed_rel.split("/")[1])

        # Inject surplus invalid entry into master JSONL
        master_p = tmp_repo / "data" / "all_witnesses_3_to_113.jsonl"
        orig_master = master_p.read_bytes()
        master_p.write_bytes(orig_master + b'{"n":115,"Z":58,"A":"+++","B":"+++"}\n')
        _expect_raises("surplus_invalid_master_entry", verify_repo, tmp_repo, False)
        master_p.write_bytes(orig_master)

        # Tamper data/records.csv line ending to bare LF
        csv_p = tmp_repo / "data" / "records.csv"
        orig_csv = csv_p.read_bytes()
        csv_p.write_bytes(orig_csv.replace(b"\r\n", b"\n"))
        _expect_raises("csv_bare_lf", validate_records_csv, tmp_repo, baseline["by_n"])
        csv_p.write_bytes(orig_csv)

    print("[PASS] verify_all.py --selftest passed (baseline + all hostile controls).")


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Standalone strict verifier for Type-II OB-ZCP release.")
    parser.add_argument("repo_pos", nargs="?", default=None, help="Optional repository root path.")
    parser.add_argument("--repo-root", dest="repo_opt", default=None, help="Repository root path.")
    parser.add_argument("--selftest", action="store_true", help="Pre-validate baseline and run hostile self-tests.")
    args = parser.parse_args(argv)
    _require(
        not (args.repo_pos is not None and args.repo_opt is not None),
        "Specify either positional repo_root or --repo-root, not both",
    )
    return args


def main(argv: list[str] | None = None) -> None:
    args = parse_args(argv)
    root = resolve_repo_root(args.repo_pos if args.repo_pos is not None else args.repo_opt)
    if args.selftest:
        run_selftest(root)
    else:
        verify_repo(root, verbose=True)


if __name__ == "__main__":
    main()
