import BeatClock
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Finite agreement and opposite long-time verdicts. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace BeatClock
variable {ω x : State}

theorem continuous_read (ω x : State) (N : ℕ) :
    Continuous fun t => read N (flow ω t x) := by
  unfold read pair response gate flow
  fun_prop

theorem finite_agreement (h : Band ω x) {T : ℝ} (ht : 0 ≤ T) {N : ℕ} (hn : 32*T ≤ N) :
    (∫ t in (0:ℝ)..T, rate (flow ω t x)) = ∫ t in (0:ℝ)..T, read N (flow ω t x) := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro t hmem
  exact rate_eq h hmem.1 (by linarith [hmem.2])

theorem budget (h : Band ω x) {T : ℝ} (ht : 0 ≤ T) :
    (∫ t in (0:ℝ)..T, rate (flow ω t x)) ≤ exp 3 - exp (3-T) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (32*T)
  rw [finite_agreement h ht hN.le]
  have hi : Continuous (fun t : ℝ => exp (3-t)) := by fun_prop
  have b := intervalIntegral.integral_mono_on ht
    ((continuous_read ω x N).intervalIntegrable (μ := volume) 0 T)
    (hi.intervalIntegrable 0 T) (fun t hmem => by
      rw [← rate_eq h hmem.1 (by linarith [hmem.2] : 32*t ≤ N)]
      exact envelope h t)
  rw [intervalIntegral.integral_comp_sub_left exp, sub_zero, integral_exp] at b
  exact b

def alwaysOn (ω x : State) (N : ℕ) (t : ℝ) :=
  PrimeWindow.value (fun j => ω j/2) (fun j => (x j + π)/2) (Finset.range (2*N)) t

theorem comparison (ω x : State) (N : ℕ) (t : ℝ) :
    alwaysOn ω x N t ≤ read N (flow ω t x) := by
  unfold alwaysOn PrimeWindow.value read
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, mul_assoc]
    refine mul_le_mul ih ?_ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (read_nonneg _ _)
    rw [PrimeWindow.phase_gate, PrimeWindow.phase_gate]
    unfold pair flow response gate
    rw [add_comm (ω (2*n)*t), add_comm (ω (2*n+1)*t)]
    exact le_max_left _ _

/-- Each fixed truncation advances at least linearly for late horizons. -/
theorem linear_floor (x : State) (N : ℕ) {a : ℝ} (ha : 0 < a)
    (hw : ∀ j, a ≤ ω j / 2) {T : ℝ} (ht : 0 < T) (hs : π/a ≤ T) :
    T * exp (-(2*(2*N:ℝ)*log 4+1)) < ∫ t in (0:ℝ)..T, read N (flow ω t x) := by
  have hc : Continuous (alwaysOn ω x N) := by unfold alwaysOn PrimeWindow.value; fun_prop
  have hi := hc.intervalIntegrable (μ := volume) 0 T
  have cmp := intervalIntegral.integral_mono_on ht.le hi
    ((continuous_read ω x N).intervalIntegrable _ _) (fun t _ => comparison ω x N t)
  apply lt_of_lt_of_le _ cmp
  by_contra! bad
  let U := Finset.range (2*N)
  have mass : (∫ t in (0:ℝ)..0+T, alwaysOn ω x N t) ≤ T * exp (-(2*(2*N:ℝ)*log 4+1)) :=
    by simpa only [zero_add] using bad
  have e := PrimeWindow.recruitment (fun i => ω i/2) (fun i => (x i+π)/2) U ht
    (fun i _ => lt_of_lt_of_le ha (hw i)) (fun _ => U) (s := 0)
    (fun _ _ => Finset.Subset.refl _) (by rw [zero_add]; exact hi) mass
  have z := PrimeWindow.union_bound (fun i => ω i/2) U ha (fun i _ => hw i) e
  unfold U at z
  rw [Finset.card_range] at z
  push_cast at z
  have hl : 0 ≤ log 4 := log_nonneg (by norm_num)
  linarith [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (2*N:ℝ)*log 4)]

theorem unbounded (x : State) (N : ℕ) {a : ℝ} (ha : 0 < a)
    (hw : ∀ j, a ≤ ω j / 2) (M : ℝ) :
    ∃ T : ℝ, 0 < T ∧ M < ∫ t in (0:ℝ)..T, read N (flow ω t x) := by
  let c := exp (-(2*(2*N:ℝ)*log 4+1))
  let T := max (π/a) (M/c)
  have ht : π/a ≤ T := le_max_left _ _
  have hp : 0 < T := lt_of_lt_of_le (by positivity) ht
  exact ⟨T, hp, lt_of_le_of_lt ((div_le_iff₀ (show 0 < c from exp_pos _)).mp (le_max_right _ _))
    (linear_floor x N ha hw hp ht)⟩
end BeatClock

#print axioms BeatClock.continuous_read
#print axioms BeatClock.finite_agreement
#print axioms BeatClock.budget
#print axioms BeatClock.comparison
#print axioms BeatClock.linear_floor
#print axioms BeatClock.unbounded
