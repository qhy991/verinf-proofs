#!/usr/bin/env python3
"""Verify zero sorry / admit / native_decide / custom axioms, privacy hygiene, and #print axioms output."""

from __future__ import annotations

import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FINDING_CLAIMS = {"model-refutation", "model-fix", "source-patch"}
FINDING_STATUS = {"open", "merged", "closed", "issue-only"}
FINDING_EVIDENCE = {"model", "observation", "silicon", "none"}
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


def check_findings() -> None:
    """Every cited theorem is a real declaration. Source-patch rows cite none."""
    catalog = json.loads((ROOT / "findings.json").read_text(encoding="utf-8"))
    rows = catalog["rows"]
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    declarations: dict[str, int] = {}
    for path in list((ROOT / "VerInf").rglob("*.lean")) + [ROOT / "VerInf.lean"]:
        clean = strip_comments(path.read_text(encoding="utf-8"))
        for match in re.finditer(r"^\s*theorem\s+([A-Za-z0-9_']+)", clean, flags=re.M):
            declarations[match.group(1)] = declarations.get(match.group(1), 0) + 1

    seen_ids: set[str] = set()
    cited = 0
    by_claim = {name: 0 for name in FINDING_CLAIMS}
    for row in rows:
        row_id = row["id"]
        if row_id in seen_ids:
            sys.exit(f"FAIL: duplicate finding id {row_id}")
        seen_ids.add(row_id)
        claim = row["claim"]
        if claim not in FINDING_CLAIMS:
            sys.exit(f"FAIL: {row_id} has unknown claim {claim}")
        if row["status"] not in FINDING_STATUS:
            sys.exit(f"FAIL: {row_id} has unknown status {row['status']}")
        if row["evidence"] not in FINDING_EVIDENCE:
            sys.exit(f"FAIL: {row_id} has unknown evidence {row['evidence']}")
        if not re.fullmatch(r"[0-9a-f]{40}", row["pin"]):
            sys.exit(f"FAIL: {row_id} pin is not a 40-hex commit")
        if row_id not in readme or row["upstream"] not in readme:
            sys.exit(f"FAIL: README is missing {row_id} or its upstream URL")
        by_claim[claim] += 1
        theorem = row["theorem"]
        if claim == "source-patch":
            if theorem is not None or row["evidence"] != "none":
                sys.exit(f"FAIL: {row_id} is a source patch and must not cite a theorem")
            continue
        if not isinstance(theorem, str) or row["evidence"] != "model":
            sys.exit(f"FAIL: {row_id} must cite one model theorem")
        short = theorem.rsplit(".", 1)[-1]
        if declarations.get(short, 0) != 1:
            sys.exit(f"FAIL: {theorem} is declared {declarations.get(short, 0)} times")
        if short not in readme:
            sys.exit(f"FAIL: README does not name {short}")
        cited += 1

    digest = (
        f"findings-digest: rows={len(rows)} theorems={cited} "
        f"source-patch={by_claim['source-patch']} "
        f"refutations={by_claim['model-refutation']} fixes={by_claim['model-fix']}"
    )
    if digest not in readme:
        sys.exit(f"FAIL: README is missing `{digest}`")
    print(f"[PASS] {digest}. Each cited name is declared once.")


def main() -> None:
    check_findings()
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
