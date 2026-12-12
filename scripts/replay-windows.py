"""Offline replay for the finite-window and switching theorems, after Mathlib setup."""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
WINDOWS = {"PrimeWindow": 16, "WindowDensity": 11, "SwitchWindow": 5}
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def require(ok, reason):
    if not ok:
        raise SystemExit(reason)


def sha(path):
    out = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            out.update(chunk)
    return out.hexdigest()


def check(data, names, env):
    cfg = data.parent / "config.json"
    cfg.write_text(json.dumps(dict(
        export_file_path=str(data), use_stdin=False, permitted_axioms=AXIOMS,
        unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
        print_success_message=True, pp_declars=names, pp_to_stdout=True,
        pp_options={"proofs": False, "width": 100})))
    return subprocess.run(["nanoda_bin", cfg], cwd=data.parent, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def negative(data, names, env):
    # In a temporary copy only, replace the final proof by the closed sort Prop.
    with data.open("rb") as f:
        prop = next(obj["ie"] for obj in map(json.loads, itertools.islice(f, 10000))
                    if obj.get("sort") == 0)
    bad = data.parent / "bad.export"
    shutil.copyfile(data, bad)
    with bad.open("r+b") as f:
        f.seek(-4096, 2)
        line = f.read().splitlines()[-1]
        last = json.loads(line)
        require("thm" in last and last["thm"]["value"] != prop, "Unexpected final theorem")
        last["thm"]["value"] = prop
        f.seek(-len(line)-1, 2)
        f.write(json.dumps(last, separators=(",", ":")).encode()+b"\n")
        f.truncate()
    r = check(bad, names, env)
    require(r.returncode and "assertion failed: self.def_eq" in r.stdout
            and "declarations with no errors" not in r.stdout, r.stdout[-1000:])
    print("Corrupted proof rejected by type mismatch.")


def replay(folder, modules):
    packages = LEAN / ".lake/packages"
    paths = []
    for dep in json.loads((LEAN / "lake-manifest.json").read_text())["packages"]:
        pkg = packages / dep["name"]
        actual = subprocess.check_output(["git", "-C", pkg, "rev-parse", "HEAD"], text=True).strip()
        require(actual == dep["rev"], "Dependency revision mismatch for "+dep["name"])
        paths.append(pkg / ".lake/build/lib/lean")
        if dep["name"] == "mathlib":
            print("Mathlib", actual)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [folder, *paths])),
               ELAN_TOOLCHAIN=(LEAN/"lean-toolchain").read_text().strip(),
               LEAN_NUM_THREADS="1", RAYON_NUM_THREADS="1")
    version = subprocess.check_output(["lean", "--version"], env=env, text=True).strip()
    require("version 4.36.0," in version, version)
    print(version)
    names = []
    for module, count in modules.items():
        src = folder / (module+".lean")
        shutil.copyfile(LEAN/src.name, src)
        body = src.read_text()
        require(not re.search(r"\b(sorry|admit|axiom|native_decide)\b", body), "Proof shortcut")
        namespace = module + "."
        if module.startswith("Beat"):
            namespace = "BeatClock."
        elif module in WINDOWS:
            namespace = "PrimeWindow."
        targets = [namespace+n for n in re.findall(r"^theorem (\w+)", body, re.M)]
        require(len(set(targets)) == len(targets) == count, "Missing theorem")
        log = subprocess.check_output(["lean", "-j1", "-s65536", "-DwarningAsError=true",
            "-o", module+".olean", src.name], cwd=folder, env=env, text=True)
        audits = re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", log)
        require([n for n,_ in audits] == targets, "Missing audit")
        # Several elementary group identities in RecordOrder use propext alone.
        for _, listing in audits:
            used = set(listing.split(", "))
            require(used == set(AXIOMS) or (module == "RecordOrder" and used == {"propext"}),
                    "Unexpected axioms")
        print(src.name, sha(src))
        print(log, end="", flush=True)
        names.extend(targets)
    data = folder / "clock.export"
    with data.open("xb") as f:
        subprocess.run(["leanexport", *modules, "--", *names], stdout=f, env=env,
                       cwd=folder, check=True)
    print("Lean export SHA256", sha(data), flush=True)
    result = check(data, names, env)
    found = re.search(r"Checked [1-9][0-9]* declarations with no errors", result.stdout)
    require(not result.returncode and found, result.stdout[-1200:])
    # Nanoda prints universe binders after polymorphic declaration names.
    for name in names:
        require(re.search(r"^theorem "+re.escape(name)+r"(?:\.\{[\w, ]+\})?\s", result.stdout, re.M), "Missing "+name)
    print(f"{len(names)} targets. Nanoda", found.group(), flush=True)
    negative(data, names, env)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--records", action="store_true", help="replay signed and unsigned record order proofs")
    group.add_argument("--relations", action="store_true", help="replay the static phase comparison")
    group.add_argument("--balance", action="store_true", help="replay conservation and collapse bounds")
    group.add_argument("--slice", action="store_true", help="replay the local fluid clock tests")
    group.add_argument("--beat", action="store_true", help="replay the autonomous model")
    opts = parser.parse_args()
    beats = {"PrimeWindow": 16, "BeatClock": 17, "BeatLimit": 6, "BeatReturn": 2, "BeatBudget": 6, "BeatSensor": 2}
    with tempfile.TemporaryDirectory(prefix="window-replay-") as temp:
        modules = {"ClockSlice": 12} if opts.slice else (beats if opts.beat else WINDOWS)
        if opts.balance:
            modules = {"ClockSlice": 12, "ClockBalance": 11, "ProfileClock": 3, "LocalProfile": 5}
        if opts.relations:
            modules = {"PrimeWindow": 16, "BeatClock": 17, "RelationOnly": 13}
        if opts.records:
            modules = {"PrimeWindow": 16, "BeatClock": 17, "RelationOnly": 13, "RecordOrder": 12, "PairKnowledge": 5}
        replay(Path(temp), modules)
