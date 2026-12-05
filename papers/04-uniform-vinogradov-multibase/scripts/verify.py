"""Rebuild the project sources against the pinned Mathlib checkout and audit all endpoints."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
TOOLCHAIN = "leanprover/lean4:v4.36.0"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT / "lean"
IMPORTS = re.compile(r"^(?:public\s+|private\s+)?import\s+([\w.]+)", re.M)


def output(args, **kwargs):
    return subprocess.check_output(args, text=True, **kwargs).strip()


def pinned(tree, revision, relevant):
    head = output(["git", "-C", str(tree), "rev-parse", "HEAD"])
    if head != revision:
        raise RuntimeError(f"{tree} is at {head}, expected {revision}")
    subprocess.run(["git", "-C", str(tree), "diff", "--quiet", "HEAD", "--", *relevant], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, required=True, help="pinned Mathlib with its normal Lake cache")
    parser.add_argument("--out", type=Path, required=True, help="dedicated persistent build directory")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--replay", action="store_true",
                        help="ask Lean's kernel to replay declarations from each new local module")
    args = parser.parse_args()
    mathlib, out = args.mathlib.resolve(), args.out.resolve()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    out.mkdir(parents=True, exist_ok=True)
    pinned(mathlib, MATHLIB, ["Mathlib", "Mathlib.lean", "lean-toolchain", "lake-manifest.json"])
    env = dict(os.environ)
    env["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + env.get("PATH", "")
    env.pop("LEAN_PATH", None)
    env["ELAN_TOOLCHAIN"] = TOOLCHAIN
    lean = output(["elan", "which", "lean"], cwd=mathlib, env=env)
    version = output([lean, "--version"], cwd=mathlib, env=env)
    if "version 4.36.0" not in version:
        raise RuntimeError(version)
    stdlib = str(Path(lean).resolve().parents[1] / "lib" / "lean")
    roots = [str((mathlib / ".lake/build/lib/lean").resolve())]
    for pkg in sorted((mathlib / ".lake/packages").glob("*")):
        libp = pkg / ".lake/build/lib/lean"
        if libp.is_dir():
            roots.append(str(libp.resolve()))
    roots.append(stdlib)
    env["LEAN_PATH"] = os.pathsep.join([str(out), *roots])
    source, graph, key = {}, {}, {}

    def resolve(name):
        if name in key:
            return key[name]
        rel = Path(*name.split(".")).with_suffix(".lean")
        root = HERE
        if not (root / rel).is_file():
            return MATHLIB
        file = root / rel
        raw = file.read_bytes()
        deps = sorted(set(IMPORTS.findall(raw.decode("utf-8"))))
        signatures = [resolve(dep) for dep in deps]
        source[name] = (root, file)
        graph[name] = {d for d in deps if d in source}
        key[name] = hashlib.sha256(raw + repr([version, MATHLIB, signatures]).encode()).hexdigest()
        return key[name]

    resolve("Main")

    def obj(n):
        return out / Path(*n.split(".")).with_suffix(".olean")

    def stamp(n):
        return obj(n).with_suffix(".sha256")

    done = {n for n in graph if n != "Main" and obj(n).is_file() and stamp(n).is_file()
            and stamp(n).read_text().strip() == key[n]}
    initial_cached = len(done)

    def build(n):
        root, file = source[n]
        binary = obj(n)
        binary.parent.mkdir(parents=True, exist_ok=True)
        temporary = binary.with_name(binary.stem + ".partial.olean")
        proc = subprocess.run([lean, "-j1", "-R", str(root), "-o", str(temporary), str(file)],
                              cwd=root, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if proc.returncode or "declaration uses 'sorry'" in proc.stdout:
            raise RuntimeError(n + "\n" + proc.stdout)
        temporary.replace(binary)
        for sidecar in temporary.parent.glob(temporary.name + ".*"):
            sidecar.replace(binary.parent / (binary.name + sidecar.name[len(temporary.name):]))
        stamp(n).write_text(key[n] + "\n")
        if n == "Main":
            (out / "axioms.log").write_text(proc.stdout)

    print(f"{version}\nmathlib={MATHLIB}\n{len(graph)} modules, {len(done)} cached", flush=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        pending, active = set(graph) - done, {}
        while pending or active:
            ready = sorted(n for n in pending if graph[n] <= done)
            for n in ready[:args.jobs - len(active)]:
                pending.remove(n)
                active[pool.submit(build, n)] = n
            if not active:
                raise RuntimeError(f"Dependency cycle: {sorted(pending)}")
            complete, _ = concurrent.futures.wait(active, return_when=concurrent.futures.FIRST_COMPLETED)
            for job in complete:
                name = active.pop(job)
                job.result()
                done.add(name)
                print(f"{len(done)}/{len(graph)} {name}", flush=True)

    declarations = re.findall(r"^#print axioms ([\w.]+)$", (HERE / "Main.lean").read_text(), re.M)
    log = (out / "axioms.log").read_text()
    axioms = {}
    for name in declarations:
        match = re.search("'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", log)
        if match is not None:
            found = {a.strip() for a in match.group(1).split(",") if a.strip()}
        elif f"'{name}' does not depend on any axioms" in log:
            found = set()
        else:
            raise RuntimeError(f"No axiom report for {name}: {log}")
        if not found <= ALLOWED:
            raise RuntimeError(f"{name}: {found - ALLOWED}")
        axioms[name] = sorted(found)

    inherited = set(line for line in (ROOT / "verification/inherited-modules.txt").read_text().splitlines() if line.strip())
    local = sorted(set(graph) - inherited)
    if args.replay:
        checker = output(["elan", "which", "leanchecker"], cwd=mathlib, env=env)

        def replay(name):
            message = output([checker, "-v", name], cwd=mathlib, env=env, stderr=subprocess.STDOUT)
            if "replaying " + name not in message.splitlines():
                raise RuntimeError(f"Missing kernel replay confirmation for {name}: {message}")
            return message

        with concurrent.futures.ThreadPoolExecutor(max_workers=min(args.jobs, 3)) as pool:
            reports = list(pool.map(replay, local))
        (out / "replay.log").write_text("\n".join(reports) + "\n")
        print(f"Replayed declarations from {len(reports)} local modules.", flush=True)

    manifest = {
        "lean": version,
        "mathlib": MATHLIB,
        "modules": len(done),
        "initial_cached": initial_cached,
        "local_modules": local,
        "kernel_replay": args.replay,
        "source_sha256": {n: hashlib.sha256(source[n][1].read_bytes()).hexdigest() for n in sorted(graph)},
        "axioms": axioms,
    }
    (out / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"Verified {len(axioms)} axiom reports.", flush=True)


if __name__ == "__main__":
    main()
