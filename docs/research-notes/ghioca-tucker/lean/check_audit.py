"""Check the Lean declaration list, its printed axiom dependencies and the optional coefficient file."""
import re
import sys
from pathlib import Path

root = Path(__file__).resolve().parent
modules = sorted((root / "DMM").glob("*.lean"))
src = "\n".join(p.read_text() for p in modules)
names = re.findall(r"(?m)^(?:@\[simp\] )?(?:theorem|lemma) (\w+)", src)
expected = ["DMM." + n for n in names]
commands = re.findall(r"(?m)^#print axioms ([\w.]+)$", (root / "Audit.lean").read_text())
if commands != expected or len(names) != len(set(names)):
    raise SystemExit("Audit.lean is stale or a declaration is duplicated")
if re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe|sorryAx|ofReduceBool)\b", src):
    raise SystemExit("Inspect proof source for unsupported declarations or tactics")
seen = []
output = Path(sys.argv[1]) if len(sys.argv) == 2 else root / "axioms.txt"
for line in output.read_text().splitlines():
    if not line.startswith("'DMM."):
        continue
    m = re.fullmatch(r"'(DMM\.\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", line)
    if not m:
        raise SystemExit("Unknown audit line " + line)
    seen.append(m[1])
    axioms = set(m[2].split(", ")) if m[2] else set()
    if axioms - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(line)
if seen != expected:
    raise SystemExit("Incomplete or stale axiom report")
print(len(names), "declarations in", len(modules), "modules. No additional axioms.")
eq = root.parent / "equations.txt"
if eq.exists():
    forms = (root / "DMM/Quintic.lean").read_text()
    rows = eq.read_text().splitlines()
    for name, line in zip(["fx", "fy", "fz", "fw", "b0"], rows, strict=True):
        block = forms.split("def " + name + " (", 1)[1].split("\n\n", 1)[0]
        lean = block.split("⟨X,Y,Z,W⟩ := p", 1)[1]
        stored = line.split(" = ")[1].replace("**", "^")
        if "".join(lean.split()) != "".join(stored.split()):
            raise SystemExit("Check form " + name)
    print("Five coefficient lists match the Lean definitions.")
