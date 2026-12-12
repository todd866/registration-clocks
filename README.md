# Registration clocks

**Can the visible clock forget a distinction that the system still carries?**

Ian Todd · Independent research software · December 2026

A mathematical and computational companion to [Poudel, Sailza & Grigolini, *Meditation-induced coherence and perennial aging* (2026)](https://doi.org/10.3389/fnetp.2026.1948000). This independent study follows the paper from renewal times through the choice of walk, the observable signal and the response after entrainment. It asks what an event does to the system that produced it.

### Can records be ordered before a clock is specified?

Two signed phase differences can settle a third. With overlap readings the same deduction can fail. [The record comparison](docs/record-order.md) constructs a partial order from recoverability, checks when a reversible write is readable, and bounds the number of coordinates needed to represent that order.

[Diagram](results/record_order.svg) · [Signed differences](lean/RecordOrder.lean) · [Overlap detector](lean/PairKnowledge.lean) · [Rust](examples/record_order.rs)

### Which assumptions come before a clock?

[What we assume about space and time](docs/relations.md) separates an unordered phase comparison from models that already supply a real parameter or a spatial field. The beat detector depends on an angular reference. A [second readout](lean/RelationOnly.lean) removes that dependence and requires no timeline. It produces a static score.

### Can a clock keep a collapsing flow smooth?

For an exact recurrent similarity profile, a common clock needs unlimited duration to keep velocity uniformly Lipschitz. Local clocks face a different constraint on whether they can agree at the endpoint. A conservation calculation separates density changes on tilted time slices from new physical effects.

[Derivation and assumptions](docs/clock-balance.md) · [Shared clock](lean/ProfileClock.lean) · [Local clocks](lean/LocalProfile.lean) · [Chart](results/clock_balance.svg)

### Can a fluid hide a local clock?

A spatially varying clock can leave one decaying shear exactly unchanged. A second mode under the same clock can reveal its spatial gradient. The test uses the incompressibility condition in the Alpöge–Buckmaster formulation and makes no claim about the physical origin of their profile.

[Fluid test and limits](docs/clock-slice.md) · [Lean](lean/ClockSlice.lean) · [Rust](examples/clock_slice.rs) · [Numerical check](results/clock_slice.csv)

### Can phase differences replace a timed switch?

In a reversible oscillator model, every finite observation agrees exactly with a sufficiently large finite clock. Yet every fixed finite prime bank eventually crosses every threshold, while the infinite clock records at most **53/54** of a unit. This requires a global readout sensitive to pairs outside any fixed finite selection. [Every continuous nonnegative phase sensor that starts positive accumulates unlimited time](lean/BeatSensor.lean) for arbitrary constant frequencies.

[Model and limits](docs/beat-clock.md) · [Lean bound](lean/BeatBudget.lean) · [Measurement obstruction](lean/BeatReturn.lean) · [Rust](examples/beat_clock.rs) · [Chart](results/beat_clock.svg)

### Can the clock keep returning to low dimension?

Yes, even infinitely often. But in this model, if recorded increments shrink exponentially and the available pool grows subexponentially, the **total underlying duration** with at most any fixed number of active oscillators is finite. A one-switch construction shows how fast the low-count intervals can shrink. It uses a prearranged schedule.

[Proof and limitations](docs/window-density.md) · [Lean bounds](lean/WindowDensity.lean) · [Switch and summability](lean/SwitchWindow.lean) · [Rust](examples/window_density.rs) · [Chart](results/window_density.svg)

### How many oscillators does a shrinking clock need?

Suppose one turn of a repeating pattern advances the recorded clock by an exponentially shrinking amount. Can a detector select different combinations of the same few oscillators to achieve that? Under a product of phase overlaps, **every fixed pool eventually fails**, however often the detector switches. A second estimate asks how many oscillators must be active together. This is a conditional test of the readout model.

[Window argument](docs/prime-window.md) · [Finite-window proof](lean/PrimeWindow.lean) · [Compactness obstruction](lean/ClockObstruction.lean) · [Rust](examples/prime_window.rs) · [Measurements](results/prime_window.csv) · [Chart](results/prime_window.svg)

### How much can one ordered clock carry?

Tick 12 and tick 232,792,572 agree on every residue clock of period 1 through 20. Every finite set of such readings repeats arbitrarily late. The full prime-power return record recovers the tick exactly. A related family of prime signals has infinite linear dimension even though a single counter generates it. This gives a test for what concentration can establish about hidden dynamics.

[Proof guide](docs/prime-time.md) · [Lean](lean/PrimeTime.lean) · [Rust](examples/prime_time.rs) · [Full cycles](results/prime_time.txt)

### Which delay does the clock remember?

Give a system one pulse, reverse its evolution, then choose when to send the next pulse. Each trial records only whether a report arrived by the deadline. In the model every preparation has the same passive history, but the later challenge reveals which delays match.

![Twelve distinct returns and a repeating three-mode control. At fixed period the peak sharpens as bandwidth grows. A fixed frequency bound limits the slope.](results/timing_echo.svg)

The synthetic count test certifies at least **12 discrete states** under a common-memory assumption. A separate [test of continuous memory](docs/timing-echo.md#5-a-finite-test-against-a-continuous-controller) rules out a plane under a stated response bound. A single real number can still encode the first delay table if arbitrary nonlinear comparisons are allowed.

[Argument and assumptions](docs/timing-echo.md) · [Lean](lean/TimingEcho.lean) · [Rust](examples/timing_echo.rs) · [Results](results/timing_echo.txt) · [Check your own counts](docs/timing-echo.md#6-reproduce-or-supply-counts)

### Can a smooth system produce a singularity in a time series?

Two smooth readings can give a sharp corner in the largest score compatible with them. Under a specified linear motion, one later reading recovers the true, smooth score. With a single scalar channel, **two samples can fail at every spacing and three suffice**. A fourth tests the motion.

![The extremal estimate has a corner. Delayed readings recover the smooth trajectory. In a separate ensemble, concentration increases the gap to the upper bound.](results/clock_shadow.svg)

There is a limit to the inference. Two vectors in a plane reproduce the entire measured history of this example, even if the underlying state lives in an infinite-dimensional Hilbert space. The [timing experiment](docs/clock-shadow.md#4-a-timing-prediction-for-the-renewal-model) predicts a pooled waiting probability from selective measurements.

[Derivation and controls](docs/clock-shadow.md) · [Lean](lean/ClockShadow.lean) · [Rust](examples/clock_shadow.rs) · [Numerical results](results/clock_shadow.txt)

### When does local competition produce a power law?

Use the same neighbours for competition and recovery. For this model on regular graphs, the first waiting law converges to the power law on every fixed window **exactly when the number of neighbours per unit tends to infinity**. Even a vanishing fraction of the population can suffice. The wiring then determines how far recovery gets before the next report.

At 16,384 units with 14 neighbours each, the estimated chance of exactly one report by time 6 was 22.1% on the hypercube and 30.0% on the ring. With recovery disabled it was 32.8% and 33.1%. The comparison uses synthetic preparations and a size-dependent speed.

[Argument and figure](docs/local-clock.md) · [Lean](lean/LocalClock.lean) · [Rust](examples/local_clock.rs) · [Results](results/local_clock.txt)

### Same first wait, different clocks

Give every unit the same number of neighbours in two networks and change only the wiring of recovery. On a balanced tree the signal can reach the population quickly enough for the next interval to start afresh. On a long spine with short side branches, reports can instead follow a Poisson clock in logarithmic time. The distinction depends on how quickly competition runs relative to each link.

![Two recovery networks with matched degrees, an event-count test and a delayed reversal](results/relay.svg)

[Derivation and assumptions](docs/relay.md) · [Lean](lean/Relay.lean) · [Rust](examples/relay.rs) · [Synthetic results](results/relay.txt)

The [delayed recovery experiment](docs/relay.md#a-sharper-experiment-at-an-intermediate-speed) predicts a change of sign. The second interval is less likely to be long than under instant reset after an early first report, and more likely after a late one. Both effects can be tested with repeated preparations.

### Where could the clock come from?

[Pairwise competition](docs/competition.md) starts with many active units. Each encounter silences one member. Each active member can report. The measured time to the first report approaches a power law as the population grows. With pair strength $c$ and report strength $b$, the limiting density exponent is $1+b/c$. A finite population eventually departs from that law.

![Report times and recovery of three hidden distinctions](results/competition.svg)

Competition can favour one group while the whole pooled event record stays identical. Changing who can report during a quiet interval reveals which group was favoured. The test uses timing alone across repeated preparations. [Mathematical argument](docs/competition.md#4-a-probe-made-entirely-of-timing) · [Lean proof](lean/Competition.lean) · [Rust experiment](examples/competition.rs) · [Numerical results](results/competition.txt).

The [dimension argument](docs/competition.md#a-dimension-bound-with-explicit-assumptions) uses independent changes to the preparation. If all of their effects must pass through one common differentiable state, the number of independent timing responses bounds its dimension from below. [Three-probe check](results/contrast.txt).

### Can the next wait arise without a global reset?

[Local recovery](docs/recovery.md) lets a report produce a short-lived signal. Single contacts reactivate quiet units while competition continues. Fast recovery approaches independent waits over a fixed number of intervals. For every finite speed the first gap still affects the immediate rate of a second report.

In a synthetic example, 29.32% of waits were long with local recovery and 29.21% with instant reset. Only the local mechanism produced a clear excess of long waits following long waits in this comparison. [Run the order test on a contiguous series](docs/recovery.md#try-one-recording-locally) · [Lean bounds](lean/Recovery.lean) · [Rust](examples/recovery.rs) · [Results](results/recovery.txt).

### Start with one renewal clock

Take a binary observable with values ±1. At each renewal, either toss a fair coin for its next sign or reverse its current sign. Both systems see exactly the same renewal times. Under fair redrawing, correlation with the starting sign is the probability of no event. Under reversal, it is the probability of an even number of events minus the probability of an odd number. This gives two very different meanings to a long interval of apparent coherence.

![Fresh and aged sign correlations for the same renewal law. At 64 bins the fair redraw values are 0.0419 and 0.4898.](results/clocks.svg)

The curves are numerical solutions of a discrete renewal equation, with $\mu=1.76$ as an illustrative input. Neither curve is fitted to an EEG. Age 256 means the observation starts 256 bins after preparation, with any number of intervening events. At lag 64, merely moving the origin raises the fair-redraw correlation from **.0419 to .4898**.

### A question about Eq. 44

In [§4.9, p. 8](https://www.frontiersin.org/journals/network-physiology/articles/10.3389/fnetp.2026.1948000/pdf#page=8), does the event matrix mean $M=I-K$? The printed $K$ is an effective relaxation operator. Applied directly as the event matrix to a probability column, it maps $(1,0)$ to $(1/2,-1/2)$. Every term with one or more events then has zero total mass. The full mixture retains just the no-event probability.

With the scalar kernel of Eq. 46 and the normalization of Eq. 43, $I-K$ gives fair redrawing. A deterministic sign flip also conserves mass and requires twice the relaxation strength with that kernel. [Derivation, prior conventions and the finite-age calculation](docs/renewal.md) · [Lean](lean/Registration.lean) · [Rust](src/main.rs).

### Can a silent event leave a memory?

[Allegrini, Aquino, Grigolini and colleagues (2005), Eq. 20](https://arxiv.org/pdf/cond-mat/0409600#page=5) give the missing clock conversion. Change the waiting law as well as the event rule, and a flip on visible changes agrees with fair redrawing on latent renewals. The default run recovers this equality with a maximum absolute correlation error of 1.7 × 10⁻¹⁶ over 257 lags on the reference machine. The matrix normalization question remains separate.

Now let a second, initially prepared relation reverse on every underlying event. Alternatively let it reverse only on visible changes. Both give the same observed sign trace. A probe after the common rhythm ends can discriminate them. [The model and its detection limit](docs/whole.md#can-a-silent-event-leave-a-memory) describe the experiment.

### A stronger test at a finite deadline

One caution about the original fixed-time score is that a hidden relation which **never changes** can match its mean. The [first-change experiment](docs/deadline.md) probes the relation at the first visible change or a fixed deadline. Even trials with no visible change contribute. Under a specified two-state update rule, two deadlines identify a relative switch rate and a constant symmetric readout error. A third deadline tests the prediction. This needs an independent probe and cannot be evaluated from the reported scaling exponents alone. [Lean](lean/Release.lean) · [Rust](examples/deadline.rs) · [Simulations](results/deadline.txt).

A [separate memory test](docs/deadline.md#how-much-memory-survives-a-common-rhythm) asks how many preparations a blinded observer can identify from the release response. With eight equally likely preparations, a one-bit memory alone can support at most 25% accuracy.

### Try it

From a checkout with a recent stable Rust toolchain, run the following. The default experiment has no third-party crates or data downloads.

```sh
cargo run --offline --locked --release
cargo test --offline --locked --release --all-targets
```

For the full numerical run, including the figures and checks, use `scripts/reproduce.sh` with Python 3.10+ and Rust. It writes to `out/` and preserves [the reference results](results/). One test requires the optional [public Chi data](docs/methods.md#optional-chi-check). For the Lean proofs with Elan, Git and Python installed, run

```sh
(cd lean && lake exe cache get)
scripts/check-lean.sh
```

The first Lean run fetches pinned dependencies. The reference run used Lean and Mathlib 4.36.0 and Cargo 1.99.1. All twenty-eight Lean files are checked with warnings treated as errors. The script also checks the [axiom reports](results/axioms/) against the standard Lean axioms.

### Follow the paper

| Question | Run with `cargo run --release` followed by the flag below | Result |
|---|---|---|
| What can a record determine? | `--example record_order` | [Recovery and ordering](docs/record-order.md) |
| How do local clocks affect conservation? | `--example clock_balance` | [Mass, momentum and energy](docs/clock-balance.md) |
| Can two flow modes distinguish a local clock? | `--example clock_slice` | [Two shear modes](docs/clock-slice.md) |
| Can participation change autonomously? | `--example beat_clock` | [Beat clock](docs/beat-clock.md) |
| How long can the count stay low? | `--example window_density` | [One-switch experiment](docs/window-density.md) |
| How many oscillators does a shrinking clock need? | `--example prime_window` | [Finite windows](docs/prime-window.md) |
| Can one tick generate infinitely many orthogonal signals? | `--example prime_time` | [Prime returns and order](docs/prime-time.md) |
| Can a later probe reveal the earlier delay? | `--example timing_echo` | [Delay and memory tests](docs/timing-echo.md) |
| Can time resolve a sharp projection? | `--example clock_shadow` | [Concentration, crossing and noise](results/clock_shadow.txt) |
| What if competition and recovery share their links? | `--example local_clock` | [Cycle, hypercube and ring](results/local_clock.txt) |
| Can fixed-degree wiring change the clock? | `--example relay` | [Paired trees and delayed recovery](results/relay.txt) |
| Does the previous wait matter? | `--example recovery` | [Autonomous recovery and a permutation test](results/recovery.txt) |
| Can pairwise competition generate the waiting law? | `--example competition` | [First report, selective probes and resolution](results/competition.txt) |
| How do fresh and aged trajectories, mass and phase compare? | `-- --csv` | [257 lags](results/clocks.csv) |
| What do the three walking rules measure on the same renewals? | `--example observables` | [Entropy, stripes, DFA and spectrum](results/observables.txt) |
| Are the return times of a phase bottleneck identifiable? | `--example passage` | [Matched quantiles and a calibrated probe](results/passage.txt) |
| How close are the brain and heart estimates in Figure 9? | `--example figure9` | [Recomputed agreement and all 9! pairings](results/figure9.txt) |
| How much do missed events affect a release test? | `--example deadline` | [Detection and error calibration](results/deadline.txt) |
| Which distinctions survive the lock? | `--example pulse` | [Release, measurement origin and order controls](results/pulse.txt) |
| How do renewal aging, intermittency and common drive compare? | `--bin baselines` | [Reference run including optional Chi](results/baselines-chi.json) |

### From the clock to the underlying system

A [countably connected model](docs/whole.md) gives every component a nonzero influence on every other one. A weighted average concentrates around a common coordinate. Under a specific registration rule the remaining differences change sign on each event. Two preparations can have exactly the same entire sequence of waits, yet differ on a local probe after release. A reset control matches the pooled first-wait distribution too. The discriminating measurement is conditional on the earlier preparation and event count.

The construction makes a hypothesis about the underlying system testable. The same signal can also come from a small controller. Neither the number of physical components nor consciousness is inferred from the exponent.

**Scope.** The [methods and evidence map](docs/methods.md) distinguishes published numbers, digitised points, public Chi data, synthetic experiments and proofs. The original Naam Jap recordings are unavailable here. The code cannot reproduce the authors' particular EEG preprocessing, event selection or participant-level fits from the article alone. [Sources and attribution](SOURCES.md).
