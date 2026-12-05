"""Check the release source hashes and the accompanying Lean audit records."""
import hashlib
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
records = root / "verification"
manifest = json.loads((records / "manifest.json").read_text(encoding="utf-8"))
sources = {module: root / "lean" / (module.replace(".", "/") + ".lean")
           for module in manifest["source_sha256"]}
if set(sources.values()) != set((root / "lean").rglob("*.lean")):
    raise SystemExit("The Lean source tree and the manifest have different module lists.")
for module, source in sources.items():
    if hashlib.sha256(source.read_bytes()).hexdigest() != manifest["source_sha256"][module]:
        raise SystemExit(f"Source hash differs for {module}.")

inherited = set(line for line in (records / "inherited-modules.txt").read_text(encoding="utf-8").splitlines() if line.strip())
local = set(manifest["local_modules"])
if local & inherited or local | inherited != set(sources):
    raise SystemExit("The lists of inherited and follow-up modules do not partition the tree.")
if manifest["modules"] != len(sources) or manifest["initial_cached"] != 0 or not manifest["kernel_replay"]:
    raise SystemExit("The manifest does not describe a cold build and kernel replay.")

replayed = re.findall(r"^replaying ([\w.]+)$", (records / "replay.log").read_text(encoding="utf-8"), re.M)
if sorted(replayed) != sorted(local):
    raise SystemExit("The replay log and the follow-up module list differ.")
endpoints = re.findall(r"^#print axioms ([\w.]+)$", sources["Main"].read_text(encoding="utf-8"), re.M)
if set(endpoints) != set(manifest["axioms"]):
    raise SystemExit("The audited declarations and Main.lean differ.")
allowed = {"propext", "Classical.choice", "Quot.sound"}
log = (records / "axioms.log").read_text(encoding="utf-8")
for name, axioms in manifest["axioms"].items():
    match = re.search("'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", log)
    if match:
        found = {part.strip() for part in match[1].split(",") if part.strip()}
    elif f"'{name}' does not depend on any axioms" in log:
        found = set()
    else:
        raise SystemExit(f"Missing axiom record for {name}.")
    if found != set(axioms) or found - allowed:
        raise SystemExit(f"Axioms differ for {name}.")
print(f"Checked {len(sources)} source hashes, {len(replayed)} module replays, "
      f"and {len(endpoints)} declaration records.")
