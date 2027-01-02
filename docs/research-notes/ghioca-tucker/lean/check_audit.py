"""Check the Lean declaration list, its printed axiom dependencies and the optional coefficient file."""
import re
import sys
from pathlib import Path

root = Path(__file__).resolve().parent
modules = sorted((root / "DMM").glob("*.lean"))
src = "\n".join(p.read_text() for p in modules)
def declarations(path):
    # Local style: public, top-level declarations in named namespaces.
    stack = []
    for line in path.read_text().splitlines():
        if m := re.fullmatch(r"namespace ([\w.]+)", line):
            stack.append(m[1])
        elif m := re.fullmatch(r"end ([\w.]+)", line):
            if not stack or stack.pop() != m[1]:
                raise SystemExit(f"Unmatched namespace in {path}")
        elif m := re.match(r"^(?:@\[simp\] )?(?:theorem|lemma) ([\w.']+)", line):
            yield ".".join(stack + [m[1]])
    if stack:
        raise SystemExit(f"Open namespace in {path}")

expected = [name for path in modules for name in declarations(path)]
imports = "".join(f"import DMM.{path.stem}\n" for path in modules)
audit = "import DMM\n\n" + "".join(f"#print axioms {name}\n" for name in expected)
if sys.argv[1:] == ["--generate"]:
    (root / "DMM.lean").write_text(imports)
    (root / "Audit.lean").write_text(audit)
    raise SystemExit
if (root / "DMM.lean").read_text() != imports:
    raise SystemExit("DMM.lean does not import exactly the project modules")
if (root / "Audit.lean").read_text() != audit or len(expected) != len(set(expected)):
    raise SystemExit("Audit.lean is stale or a declaration is duplicated")
if re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe|sorryAx|ofReduceBool)\b", src):
    raise SystemExit("Inspect proof source for unsupported declarations or tactics")
seen = []
output = Path(sys.argv[1]) if len(sys.argv) == 2 else root / "axioms.txt"
for line in output.read_text().splitlines():
    if not line.startswith("'DMM."):
        continue
    m = re.fullmatch(r"'(DMM\.[\w.']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", line)
    if not m:
        raise SystemExit("Unknown audit line " + line)
    seen.append(m[1])
    axioms = set(m[2].split(", ")) if m[2] else set()
    if axioms - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(line)
if seen != expected:
    raise SystemExit("Incomplete or stale axiom report")
print(len(expected), "declarations in", len(modules), "modules. No additional axioms.")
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
