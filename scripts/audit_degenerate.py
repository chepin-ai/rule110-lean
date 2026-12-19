#!/usr/bin/env python3
"""Fail unless the degenerate bridge is a theorem with no self-axiom or sorry."""
import re
import sys
from pathlib import Path

TARGET = "cook_cts_eval_sim_at_data_cones_origin_step_degenerate"
source = Path(sys.argv[1]).read_text()
log = Path(sys.argv[2]).read_text()
assert re.search(r"(?m)^theorem\s+" + re.escape(TARGET) + r"\b", source), "target is not a theorem"
assert not re.search(r"(?m)^axiom\s+" + re.escape(TARGET) + r"\b", source), "target remains an axiom"
for forbidden in ("sorryAx", "Lean.ofReduceBool"):
    assert forbidden not in log, f"forbidden dependency: {forbidden}"
# The quoted theorem names contain TARGET; inspect only the dependency lists.
for line in log.splitlines():
    if "depends on axioms:" in line:
        deps = line.split("depends on axioms:", 1)[1]
        assert TARGET not in deps, f"deleted degenerate axiom still used: {line}"
assert "does not depend on any axioms" in log or "depends on axioms:" in log
print("DEGENERATE_DISCHARGE_AUDIT=PASS")
