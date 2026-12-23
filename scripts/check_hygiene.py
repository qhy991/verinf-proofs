#!/usr/bin/env python3
"""Verify zero sorry / admit / native_decide / custom axioms, privacy hygiene, and #print axioms output."""

from __future__ import annotations

import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_PRIVACY_PATTERNS = (
    r"/Users/",
    r"infiniai",
    r"GLM-5",
    r"DeepSeek-V4",
    r"sglang-plugin",
    r"vllm-plugin",
)


def strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", src)


def main() -> None:
    lean_files = sorted((ROOT / "VerInf").rglob("*.lean")) + [ROOT / "VerInf.lean"]
    total_thms = 0
    total_loc = 0
    for f in lean_files:
        raw = f.read_text(encoding="utf-8")
        total_loc += len(raw.splitlines())
        for pat in FORBIDDEN_PRIVACY_PATTERNS:
            if re.search(pat, raw, flags=re.IGNORECASE):
                sys.exit(f"FAIL: sensitive pattern '{pat}' found in {f.relative_to(ROOT)}")
        clean = strip_comments(raw)
        for bad in ("sorry", "admit", "native_decide"):
            hits = re.findall(rf"\b{bad}\b", clean)
            if hits:
                sys.exit(f"FAIL: forbidden token '{bad}' found in {f.relative_to(ROOT)}")
        if re.search(r"^\s*axiom\s+", clean, flags=re.M):
            sys.exit(f"FAIL: custom axiom declaration found in {f.relative_to(ROOT)}")
        total_thms += len(re.findall(r"^\s*(?:theorem|lemma)\s+", clean, flags=re.M))

    print(
        f"[PASS] Static & privacy hygiene clean across {len(lean_files)} files "
        f"({total_loc} LOC, {total_thms} theorems): 0 sorry, 0 admit, 0 native_decide, 0 custom axioms."
    )

    res = subprocess.run(
        ["lake", "env", "lean", "scripts/verify_axioms.lean"],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    if res.returncode != 0:
        print(res.stdout)
        print(res.stderr)
        sys.exit(f"FAIL: verify_axioms.lean exited with code {res.returncode}")

    checked = 0
    for m in re.finditer(
        r"'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",
        res.stdout,
        flags=re.S,
    ):
        thm, ax_str = m.group(1), m.group(2)
        if ax_str is not None:
            axioms = {a.strip() for a in ax_str.split(",") if a.strip()}
            disallowed = axioms - ALLOWED_AXIOMS
            if disallowed:
                sys.exit(f"FAIL: {thm} uses disallowed axioms: {sorted(disallowed)}")
        checked += 1

    assert checked == 43, f"Expected 43 flagship theorems checked, got {checked}"
    print(
        f"[PASS] Verified #print axioms for all {checked} flagship theorems: "
        f"standard Lean 4.19 core axioms only ({sorted(ALLOWED_AXIOMS)})."
    )


if __name__ == "__main__":
    main()
