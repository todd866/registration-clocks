#!/bin/sh
# Offline by design. Write results into out/ without modifying reference results.
set -eu
cd "$(dirname "$0")/.."
mkdir -p out
cargo test --locked --offline --release --all-targets
cargo run --locked --offline --release > out/clocks.txt
cargo run --locked --offline --release -- --csv > out/clocks.csv
for x in observables pulse figure9 passage deadline competition recovery relay local_clock clock_shadow timing_echo prime_time; do
  cargo run --locked --offline --release --example "$x" > "out/$x.txt"
done
cargo run --locked --offline --release --example prime_window > out/prime_window.csv
cargo run --locked --offline --release --example window_density > out/window_density.csv
cargo run --locked --offline --release --example beat_clock > out/beat_clock.csv
cargo run --locked --offline --release --example clock_slice > out/clock_slice.csv
cargo run --locked --offline --release --example clock_balance > out/clock_balance.csv
cargo run --locked --offline --release --example record_order > out/record_order.csv
cargo run --locked --offline --release --example timing_echo -- --csv > out/timing_echo.csv
cargo run --locked --offline --release --example timing_echo -- --csv repeat > out/timing_repeat.csv
cargo run --locked --offline --release --example timing_echo -- --faces > out/timing_faces.csv
cargo run --locked --offline --release --example timing_echo -- --face-counts out/timing_faces.csv > out/timing_faces.txt
cargo run --locked --offline --release --example timing_echo -- --counts out/timing_echo.csv > out/timing_counts.txt
if [ -n "${CHI_DATA:-}" ]; then
  python3 scripts/chi.py --directory "$CHI_DATA"
  cargo test --locked --offline --release --bin baselines -- --ignored
fi
cargo run --locked --offline --release --bin baselines > out/baselines.json
cargo run --locked --offline --release --example competition -- --csv > out/competition.csv
python3 scripts/contrast.py out > out/contrast.txt
python3 scripts/competition_plot.py out
python3 scripts/recovery_plot.py out
python3 scripts/relay_plot.py out
python3 scripts/local_clock_plot.py out
python3 scripts/clock_shadow_plot.py out
python3 scripts/timing_echo_plot.py out
python3 scripts/prime_window_plot.py out
python3 scripts/density_plot.py out
python3 scripts/beat_plot.py out
python3 scripts/balance_plot.py out
python3 scripts/record_plot.py out
python3 scripts/plot.py out
python3 scripts/check.py
