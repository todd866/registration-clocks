#!/bin/sh
# Run after 'lake exe cache get' in lean/. Fail on warnings and proof holes.
set -eu
cd "$(dirname "$0")/../lean"
mkdir -p ../out/axioms
for name in ClockShadow LocalClock Relay Recovery Competition Release Registration ParallelConstruction Pulse Passage; do
  log="../out/axioms/$name.txt"
  lake env lean -DwarningAsError=true "$name.lean" > "$log" || { cat "$log"; exit 1; }
  python3 - "$name.lean" "$log" <<'PY'
import pathlib, re, sys
source, report = (pathlib.Path(p).read_text() for p in sys.argv[1:])
checks = re.findall(r"^#print axioms (\w+)", source, re.M)
audits = re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", report)
if not checks or [n.split('.')[-1] for n,_ in audits] != checks:
    raise SystemExit("missing or inconsistent axiom reports")
for name, listing in audits:
    extra = {k.strip() for k in listing.split(',')} - {'propext','Classical.choice','Quot.sound'}
    if extra:
        raise SystemExit(f"{name}: unexpected axioms {extra}")
print(f"{sys.argv[1]}  {len(checks)} declarations checked")
PY
done
