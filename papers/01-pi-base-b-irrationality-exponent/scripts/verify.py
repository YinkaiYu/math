"""Rebuild the proof from source using a pinned Mathlib checkout (Linux/WSL)."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PIN = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
TOOLCHAIN = (ROOT / "lean-toolchain").read_text().strip()
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("mathlib", type=Path, help="Mathlib checkout with downloaded oleans")
parser.add_argument("--jobs", type=int, choices=range(1, 5), default=2)
parser.add_argument("--output", type=Path, help="new or empty build directory")
args = parser.parse_args()
mathlib = args.mathlib.resolve()
if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=mathlib, text=True).strip() != PIN:
    raise SystemExit("Mathlib revision mismatch")
if (mathlib / "lean-toolchain").read_text().strip() != TOOLCHAIN:
    raise SystemExit("Lean version mismatch")
out = args.output.resolve() if args.output else Path(tempfile.mkdtemp(prefix="pi-power-"))
out.mkdir(exist_ok=True, parents=True)
if any(out.iterdir()):
    raise SystemExit("Build output must be empty")
source = ROOT / "lean"
paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=mathlib, text=True)
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out)] +
           [str((mathlib / p).resolve()) for p in paths.strip().split(os.pathsep) if p]))
modules = {}
source_hashes = {}
def visit(name):
    if name in modules:
        return
    file = source.joinpath(*name.split(".")).with_suffix(".lean")
    imports = re.findall(r"^(?:public )?import\s+([\w.]+)", file.read_text(), re.M)
    deps = {i for i in imports if source.joinpath(*i.split(".")).with_suffix(".lean").exists()}
    modules[name] = deps
    for dep in deps:
        visit(dep)
visit("Main")
def compile_module(name):
    rel = Path(*name.split(".")).with_suffix(".lean")
    file = source / rel
    source_hashes[file] = hashlib.sha256(file.read_bytes()).digest()
    obj = (out / rel).with_suffix(".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    result = subprocess.run(["lean", "+" + TOOLCHAIN, "-j1", "-M", "11200", "-o", str(obj), str(rel)],
                            cwd=source, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode or re.search(r"declaration uses 'sorry'", result.stdout):
        raise RuntimeError(f"{name}\n{result.stdout}")
done = set()
running = {}
heavy = ("WeightedPullbackDegree", "WeightedGlobalSectionBound", "AdmissibleMatrixGeometry")
print(f"Building {len(modules)} modules in {out}", flush=True)
with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
    while len(done) < len(modules):
        ready = sorted(n for n, deps in modules.items() if n not in done and n not in running and deps <= done)
        exclusive = next((n for n in ready if n.endswith(heavy)), None)
        if exclusive:
            ready = [] if running else [exclusive]
        if not any(n.endswith(heavy) for n in running):
            for name in ready[:args.jobs-len(running)]:
                running[name] = pool.submit(compile_module, name)
        if not running:
            raise RuntimeError("Cyclic dependency graph")
        finished, _ = concurrent.futures.wait(running.values(), return_when=concurrent.futures.FIRST_COMPLETED)
        for name in list(running):
            if running[name] in finished:
                running.pop(name).result()
                done.add(name)
        if len(done) % 50 == 0:
            print(f"{len(done)}/{len(modules)}", flush=True)
if any(hashlib.sha256(path.read_bytes()).digest() != digest for path, digest in source_hashes.items()):
    raise SystemExit("Proof sources changed during the build; rerun on the final source tree")
coverage = json.loads((ROOT / "verification" / "paper-theorems.json").read_text())
names = [name for group in coverage.values() for name in group]
audit = out / "Audit.lean"
audit.write_text("import Main\n" + "".join("#print axioms " + n + "\n" for n in names))
report = subprocess.check_output(["lean", "+" + TOOLCHAIN, audit.name], cwd=out, env=env, text=True)
rows = re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]+)\]", report)
expected = {"propext", "Classical.choice", "Quot.sound"}
if [n for n, _ in rows] != names or any({a.strip() for a in ax.split(",")} - expected for _, ax in rows):
    raise RuntimeError(report)
(out / "axioms.txt").write_text(report)
print(report, end="")
