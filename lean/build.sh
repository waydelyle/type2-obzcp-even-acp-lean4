#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$DIR"

LEAN_BIN="${LEAN_BIN:-lean}"
LAKE_BIN="${LAKE_BIN:-lake}"

echo "=== Pure Init-Only Lean 4.36.0 Build and Axiom Audit ==="
echo "Lean version: $($LEAN_BIN --version)"
echo ""

echo "--- Step 1: lake build ---"
"$LAKE_BIN" build

echo ""
echo "--- Step 2: Static hygiene checks (sorry, native_decide, custom axioms, Unicode dashes) ---"
python3 - <<'PY'
import glob, re, sys

files = sorted(glob.glob("*.lean")) + ["build.sh", "lakefile.toml"]
errors = []
for fn in files:
    with open(fn, "r", encoding="utf-8") as f:
        text = f.read()
    if "\u2014" in text:
        errors.append(f"{fn}: contains U+2014 em dash")
    if "\u2013" in text:
        errors.append(f"{fn}: contains U+2013 en dash")
    if fn.endswith(".lean"):
        no_block = re.sub(r"/-.*?-/", "", text, flags=re.S)
        no_line = re.sub(r"--.*", "", no_block)
        for forbidden in ["sorry", "native_decide", "axiom"]:
            if re.search(r"\b" + forbidden + r"\b", no_line):
                errors.append(f"{fn}: forbidden token '{forbidden}' in code")
if errors:
    for e in errors:
        print("FAIL:", e)
    sys.exit(1)
print("[OK] Zero sorry, zero native_decide, zero custom axioms, zero em/en dashes.")
PY

echo ""
echo "--- Step 3: Exhaustive #print axioms audit on ALL 137 public theorems ---"
python3 - "$LAKE_BIN" <<'PY'
import re, subprocess, sys

lake_bin = sys.argv[1]
mods = ["ZcpCore", "ZcpTheorems", "ZcpObstructions", "ZcpWitnesses"]
public_thms = []
for m in mods:
    text = open(f"{m}.lean", encoding="utf-8").read()
    no_block = re.sub(r"/-.*?-/", "", text, flags=re.S)
    for line in no_block.splitlines():
        mt = re.match(r"^\s*theorem\s+([A-Za-z0-9_']+)", line)
        if mt:
            public_thms.append(mt.group(1))

stdin_lines = [f"import {m}" for m in mods] + ["open Zcp"] + [f"#print axioms {t}" for t in public_thms]
proc = subprocess.run([lake_bin, "env", "lean", "-j1", "--stdin"], input="\n".join(stdin_lines) + "\n", text=True, capture_output=True)
if proc.returncode != 0:
    print(proc.stdout)
    print(proc.stderr)
    sys.exit(proc.returncode)

allowed = {"propext", "Classical.choice", "Quot.sound"}
lines = [l.strip() for l in proc.stdout.splitlines() if l.strip()]
checked = 0
zero_ax = 0
used = set()
for line in lines:
    if "does not depend on any axioms" in line:
        checked += 1
        zero_ax += 1
        continue
    m = re.match(r"^'([^']+)' depends on axioms: \[(.*)\]$", line)
    if not m:
        print(f"FAIL: unexpected axiom audit line: {line}")
        sys.exit(1)
    thm, ax_str = m.group(1), m.group(2)
    axs = {a.strip() for a in ax_str.split(",") if a.strip()}
    bad = axs - allowed
    if bad:
        print(f"FAIL: {thm} uses disallowed axioms: {sorted(bad)}")
        sys.exit(1)
    used |= axs
    checked += 1

assert checked == len(public_thms), f"Expected {len(public_thms)} axiom lines, got {checked}"
print(f"[OK] Audited ALL {checked}/{len(public_thms)} public theorems ({zero_ax} zero-axiom); axioms used: {sorted(used)}.")
PY

echo "=== BUILD AND AXIOM AUDIT SUCCEEDED (exit 0) ==="
