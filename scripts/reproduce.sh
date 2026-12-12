#!/bin/sh
# Offline by design. Write results into out/ without modifying reference results.
set -eu
cd "$(dirname "$0")/.."
mkdir -p out
cargo test --locked --offline --release --all-targets
cargo run --locked --offline --release > out/clocks.txt
cargo run --locked --offline --release -- --csv > out/clocks.csv
for x in observables pulse figure9 passage deadline; do
  cargo run --locked --offline --release --example "$x" > "out/$x.txt"
done
if [ -n "${CHI_DATA:-}" ]; then
  python3 scripts/chi.py --directory "$CHI_DATA"
  cargo test --locked --offline --release --bin baselines -- --ignored
fi
cargo run --locked --offline --release --bin baselines > out/baselines.json
python3 scripts/plot.py out
python3 scripts/check.py
