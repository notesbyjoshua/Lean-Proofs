"""Merge the PDF-location inventory with this audit's verdicts; check the DAG."""
import csv
from pathlib import Path

root = Path(__file__).resolve().parents[1]
cols = ["label", "status", "depends_on", "issue", "repair", "evidence"]
conditional = {"eq:bootstrap", "eq:M", "eq:R", "refined:straddle", "eq:margin", "cand:main"}
unresolved = {"conj:main", "shadow:conj"}
with (root.parent / "Audit/LEMMA_LEDGER.tsv").open() as f:
    old = list(csv.DictReader(f, delimiter="\t"))
rows = []
for item in old:
    key = item["label"]
    status = "PASS"
    repair = "See written audit."
    evidence = "AUDIT_REPORT.md / Original manuscript chains"
    if key in unresolved:
        status, repair = "NOT CHECKED", "Open universal conjecture; no general proof supplied."
    elif key in conditional:
        status, repair = "CONDITIONAL", "Retain candidate scope; complete end-to-end refined combinatorial derivation."
    elif key == "appendix:checks":
        repair = "PASS for printed arithmetic only; matching TeX verbatim source unavailable."
        evidence = "CHECKS/existing_arithmetic.py; CHECKS/appendix.stdout"
    if key == "shadow:ex:rankfail":
        repair, evidence = "Example verified. Rank claim separately refuted below.", "COUNTEREXAMPLES/rank-obstruction.json"
    if key in {"lem:privacy", "lem:gap", "lem:supply", "lem:budget", "lem:hit",
               "lem:few", "lem:cap", "near:parity", "near:reserve", "thm:near", "cor:witness"}:
        evidence = "AUDIT_REPORT.md / Shared lemmas and near-star prerequisite"
    if key in {"mixed:oneside","mixed:straddle","thm:main"}:
        repair = "Use expanded endpoint coverage, rounding and packing arguments in the report and PATCH.tex."
    rows.append(dict(zip(cols, [key,status,item["dependencies"],item["PDF reference"] + ", " + item["claim"],
                               repair,evidence])))
rows.append(dict(zip(cols, ["shadow:unrestricted-rank","FAIL","shadow:ex:rankfail",
                           "Full augmented pair-incidence rank without restrictions", "Retain restricted hypotheses.",
                           "COUNTEREXAMPLES/rank-obstruction.json"])))
with (root / "CHECKS/new_ledger.tsv").open() as f:
    rows.extend(csv.DictReader(f, delimiter="\t"))
keys = {row["label"] for row in rows}
assert len(keys) == len(rows)
deps = {row["label"]:set(filter(None,row["depends_on"].split(","))) for row in rows}
assert all(pred <= keys for pred in deps.values())
seen = set()
while len(seen) < len(keys):
    ready = {key for key in keys-seen if deps[key] <= seen}
    assert ready, "cycle in proof dependency inventory"
    seen.update(ready)
with (root / "LEMMA_LEDGER.tsv").open("w") as f:
    out = csv.DictWriter(f,cols,delimiter="\t",lineterminator="\n")
    out.writeheader()
    out.writerows(rows)
print(f"{len(rows)} distinct claims; dependency names and acyclic ordering verified")
