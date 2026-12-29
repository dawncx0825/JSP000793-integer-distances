"""Check each printed Lean reference and export theorem types and dependencies."""
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent
lean = root / "lean"
paper = (root / "paper/disk.typ").read_text()
decls = {}
for f in [lean / "Paper.lean", *sorted((lean / "JSP793").glob("*.lean"))]:
    ns = ""
    for i, line in enumerate(f.read_text().splitlines(), 1):
        if line.startswith("namespace "):
            ns = line.split()[1]
        if m := re.match(r"^(?:lemma|theorem) ([a-zA-Z_0-9.]+)\b", line):
            decls[f"{ns}.{m[1]}"] = (f.relative_to(root).as_posix(), i)

names = {}
index = ["# Paper to Lean index", "",
    "All names are relative to JSP793. The line number follows the source file. "
    "The [full transcript](audit.log) prints the theorem types and axiom dependencies. "
    "These checks validate the formal declarations. The prose correspondence needs human review.", ""]
for page in paper.split("#pagebreak()"):
    title = re.search(r"^= (.+)$", page, re.M)[1]
    refs = re.findall(r'^#refs\("([^"]+)"\)', page, re.M)
    if not refs or len(refs) != page.count('#refs('):
        raise SystemExit(f"Missing or malformed Lean references in {title}")
    index += [f"## {title}", "", "| Block | Declaration | Source |", "| --- | --- | --- |"]
    for n, ref in enumerate(refs, 1):
        for short in ref.split():
            name = "JSP793." + short
            if name not in decls:
                raise SystemExit(f"Missing theorem {name}")
            f, line = decls[name]
            index.append(f"| {n} | `{short}` | [{Path(f).name} L{line}]({f}#L{line}) |")
            names[name] = True
    index.append("")

audit = ["import Paper", ""]
for name in ("Avoids", "Areas", "LebAreas", "M", "Mesh.permitted", "Mesh.square",
             "Mesh.candidates", "Mesh.alpha", "Mesh.cell", "Mesh.region", "Mesh.value",
             "Mesh.base", "Mesh.total", "Mesh.digit", "Paper.scale", "Paper.stage", "Paper.term"):
    audit.append("#print JSP793." + name)
for name in names:
    audit.extend([f"#check {name}", f"#print axioms {name}"])
s = "\n".join(audit) + "\n"
p = subprocess.run(["lake", "env", "lean", "--stdin"], input=s, text=True,
                   cwd=lean, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
if p.returncode:
    raise SystemExit(p.stdout)
for name in names:
    hit = [line for line in p.stdout.splitlines() if line.startswith("'" + name + "' ")]
    if len(hit) != 1:
        raise SystemExit(f"Unverified axiom output for {name}")
    if "does not depend on any axioms" in hit[0]:
        continue
    match = re.search(r"depends on axioms: \[(.*)\]$", hit[0])
    if not match or set(match[1].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(hit[0])
(root / "INDEX.md").write_text("\n".join(index))
(lean / "Audit.lean").write_text(s)
(root / "audit.log").write_text(p.stdout)
print(f"Verified {len(names)} distinct declarations across {paper.count('#refs(')} reference blocks.")
