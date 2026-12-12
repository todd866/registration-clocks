#!/bin/sh
# Run after 'lake exe cache get' in lean/. Fail on warnings and proof holes.
set -eu
cd "$(dirname "$0")/../lean"
mkdir -p ../out/axioms ../out/olean
# Build the local imports before their dependants.
export LEAN_PATH="$PWD/../out/olean${LEAN_PATH:+:$LEAN_PATH}"
for name in ClockShadow TimingEcho PrimeTime PrimeWindow ClockObstruction WindowDensity SwitchWindow BeatClock RecordOrder RelationOnly PairKnowledge BeatLimit BeatReturn BeatBudget BeatSensor ClockSlice ClockBalance ProfileClock LocalProfile LocalClock Relay Recovery Competition Release Registration ParallelConstruction Pulse Passage; do
  log="../out/axioms/$name.txt"
  set --
  if [ "$name" = ClockShadow ] || [ "$name" = PrimeWindow ] || [ "$name" = WindowDensity ] || [ "$name" = BeatClock ] || [ "$name" = BeatLimit ] || [ "$name" = BeatReturn ] || [ "$name" = ClockSlice ] || [ "$name" = ClockBalance ] || [ "$name" = ProfileClock ] || [ "$name" = RecordOrder ] || [ "$name" = RelationOnly ]; then
    set -- -o "../out/olean/$name.olean"
  fi
  lake env lean -DwarningAsError=true "$@" "$name.lean" > "$log" || { cat "$log"; exit 1; }
  python3 - "$name.lean" "$log" <<'PY'
import pathlib, re, sys
source, report = (pathlib.Path(p).read_text() for p in sys.argv[1:])
checks = re.findall(r"^#print axioms ([\w.]+)", source, re.M)
audits = re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", report)
if not checks or len(audits) != len(checks) or not all(
        (n if '.' in expected else n.split('.')[-1]) == expected
        for (n, _), expected in zip(audits, checks)):
    raise SystemExit("missing or inconsistent axiom reports")
for name, listing in audits:
    extra = {k.strip() for k in listing.split(',')} - {'propext','Classical.choice','Quot.sound'}
    if extra:
        raise SystemExit(f"{name}: unexpected axioms {extra}")
print(f"{sys.argv[1]}  {len(checks)} declarations checked")
PY
done
