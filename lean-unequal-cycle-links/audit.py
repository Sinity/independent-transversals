# SPDX-License-Identifier: Apache-2.0
"""Check the nine axiom reports printed by Cycle.lean."""
from pathlib import Path
import re
import sys

expected = {
    "Cycle." + name for name in (
        "load", "harmonic", "scalar", "periodic", "telescope",
        "local_bound", "product_bound", "boundary", "free_triangle",
    )
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
report = Path(sys.argv[1]).read_text()
for name, body in re.findall(r"'([^'\n]+)' depends on axioms: \[([^\]]*)\]", report):
    if name not in expected:
        raise SystemExit(f"Duplicate or unexpected theorem: {name}")
    expected.remove(name)
    extra = {item.strip() for item in body.split(",")} - allowed
    if extra:
        raise SystemExit(f"Unexpected axioms for {name}: {sorted(extra)}")
if expected:
    raise SystemExit(f"Missing axiom reports: {sorted(expected)}")
print("Checked all nine axiom lists.")
