import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C9. What does a clock made from bottleneck exits identify?

Positive outgoing branch, exit at x = 1. Time units set the coefficient of
x^(p+1) to 1/p. The reset has CDF x^q on (0,1), with p,q positive.
All distributional comparisons below are pointwise in the input quantile.
No physiological event extraction or probabilistic independence is assumed.
-/

noncomputable section
namespace Grigolini2026.Passage

/-- Exact chart of the critical Adler equation, not a Taylor expansion. -/
theorem adler_chart {x : ℝ → ℝ} {t K : ℝ}
    (h : HasDerivAt x (K * x t ^ 2) t) :
    HasDerivAt (fun s => Real.pi / 2 + 2 * Real.arctan (x s))
      (K - K * Real.sin (Real.pi / 2 + 2 * Real.arctan (x t))) t := by
  have d := (((Real.hasDerivAt_arctan (x t)).comp t h).const_mul (2 : ℝ)).const_add
    (Real.pi / 2)
  have e : K - K * Real.sin (Real.pi / 2 + 2 * Real.arctan (x t)) =
      2 * (1 / (1 + x t ^ 2) * (K * x t ^ 2)) := by
    rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.cos_two_mul,
        Real.cos_arctan, div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [e]
  exact d

def remaining (p x : ℝ) : ℝ := x ^ (-p) - 1

def reset (q u : ℝ) : ℝ := u ^ (1 / q)

/-- Time to exit decreases at unit speed along every positive solution. -/
theorem countdown {p t : ℝ} {x : ℝ → ℝ} (hp : 0 < p) (hx : 0 < x t)
    (h : HasDerivAt x ((x t) ^ (p + 1) / p) t) :
    HasDerivAt (fun s => remaining p (x s)) (-1) t := by
  have d := (h.rpow_const (p := -p) (Or.inl hx.ne')).sub_const 1
  have e : (x t) ^ (p + 1) / p * -p * (x t) ^ (-p - 1) = -1 := by
    rw [show -p - 1 = -(p + 1) by ring, Real.rpow_neg hx.le]
    field_simp
  rw [e] at d
  exact d

/-- Reset followed by drift, expressed in a common input u. -/
theorem wait_quantile {u : ℝ} (hu : 0 < u) (p q : ℝ) :
    remaining p (reset q u) = u ^ (-(p / q)) - 1 := by
  unfold remaining reset
  rw [← Real.rpow_mul hu.le]
  ring_nf

/-- For uniform input u, the length of this initial interval is the survival. -/
theorem wait_gt_iff {p q u t : ℝ} (hp : 0 < p) (hq : 0 < q) (hu : 0 < u)
    (ht : 0 ≤ t) :
    t < remaining p (reset q u) ↔ u < (1 + t) ^ (-(q / p)) := by
  rw [wait_quantile hu, lt_sub_iff_add_lt, add_comm t]
  have he : ((1 + t) ^ (-(q / p))) ^ (-(p / q)) = 1 + t := by
    rw [← Real.rpow_mul (by positivity), show -(q / p) * -(p / q) = 1 by field_simp,
        Real.rpow_one]
  have hh := (Real.rpow_lt_rpow_iff_of_neg
    (Real.rpow_pos_of_pos (show 0 < 1 + t by positivity) (-(q / p))) hu
    (neg_neg_of_pos (div_pos hp hq)))
  rw [he] at hh
  exact hh

/-- Identical waits for every sequence, including dependent reset quantiles. -/
theorem same_record {p q r s : ℝ} (h : p / q = r / s)
    (u : ℕ → ℝ) (hu : ∀ i, 0 < u i) :
    (fun i => remaining p (reset q (u i))) =
    (fun i => remaining r (reset s (u i))) := by
  funext i
  rw [wait_quantile (hu i), wait_quantile (hu i), h]

/-- Example calibrated to the printed pre-meditation index, treated as exact. -/
theorem example_183 (u : ℕ → ℝ) (hu : ∀ i, 0 < u i) :
    (fun i => remaining 1 (reset (83 / 100) (u i))) =
    (fun i => remaining (100 / 83) (reset 1 (u i))) :=
  same_record (by norm_num) u hu

/-- Transit between two fixed levels within the same traversal. -/
def transit (p a b : ℝ) := remaining p a - remaining p b

/-- Actual elapsed time on any positive solution segment, up to the exit.
The derivative hypotheses concern the smooth drift, before resetting. -/
theorem elapsed {p a b : ℝ} {x : ℝ → ℝ} (hp : 0 < p) (hab : a < b)
    (hx : ∀ t ∈ Set.Icc a b, 0 < x t)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt x ((x t) ^ (p + 1) / p) t) :
    b - a = transit p (x a) (x b) := by
  have h := fun t ht => countdown hp (hx t ht) (hd t ht)
  obtain ⟨_, _, hs⟩ := exists_hasDerivAt_eq_slope (fun t => remaining p (x t))
    (fun _ => -1) hab (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => h t (Set.Ioo_subset_Icc_self ht))
  have he := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hs
  unfold transit
  linarith

/-- Scaling both levels toward the bottleneck scales transit time exactly. -/
theorem transit_scale {a b r : ℝ} (p : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    transit p (a / r) (b / r) = r ^ p * transit p a b := by
  unfold transit remaining
  rw [Real.div_rpow ha.le hr.le, Real.div_rpow hb.le hr.le,
      Real.rpow_neg hr.le, div_inv_eq_mul, div_inv_eq_mul]
  ring

/-- Three distinct levels, one passage. The reset and the common time unit cancel. -/
theorem three_levels {p a r : ℝ} (hp : 0 < p) (ha : 0 < a) (hr : 1 < r) :
    transit p (a / r / r) (a / r) / transit p (a / r) a = r ^ p := by
  have hr0 : 0 < r := by linarith
  have h : 0 < transit p (a / r) a := by
    unfold transit remaining
    have lt := (Real.rpow_lt_rpow_iff_of_neg ha (div_pos ha hr0) (neg_neg_of_pos hp)).mpr
      (div_lt_self ha hr)
    linarith
  rw [transit_scale p (div_pos ha hr0) ha hr0, mul_div_cancel_right₀ _ h.ne']

/-- A bound for the loss of usable observation time. A slow phase estimate
trims d at each end of every long enough segment. If the discarded fraction
exceeds one fifth, a rule requiring 80% support cannot pass. -/
theorem coverage_limit {total masked trim runs usable : ℝ}
    (hbound : usable ≤ total - masked - 2 * trim * runs)
    (hcost : total < 5 * (masked + 2 * trim * runs)) :
    usable < 4 / 5 * total := by linarith

/-- The same ratio in a fixed coordinate forces the same drift exponent. -/
theorem identifies_p {p s a r : ℝ} (hp : 0 < p) (hs : 0 < s) (ha : 0 < a) (hr : 1 < r)
    (h : transit p (a / r / r) (a / r) / transit p (a / r) a =
         transit s (a / r / r) (a / r) / transit s (a / r) a) : p = s := by
  rw [three_levels hp ha hr, three_levels hs ha hr] at h
  exact (show StrictMono (fun w : ℝ => r ^ w) from
    fun _ _ hlt => Real.rpow_lt_rpow_of_exponent_lt hr hlt).injective h

/-- A power readout changes the apparent exponent. Calibration matters. -/
theorem power_readout {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (p : ℝ) :
    remaining (p / c) (x ^ c) = remaining p x := by
  unfold remaining
  rw [← Real.rpow_mul hx.le, show c * -(p / c) = -p by field_simp]

/-- Positive trajectories in a power coordinate become exactly quadratic. -/
theorem quadratic_readout {p t : ℝ} {x : ℝ → ℝ} (hp : 0 < p) (hx : 0 < x t)
    (h : HasDerivAt x ((x t) ^ (p + 1) / p) t) :
    HasDerivAt (fun s => (x s) ^ p) (((x t) ^ p) ^ 2) t := by
  have d := h.rpow_const (p := p) (Or.inl hx.ne')
  have e : x t ^ (p + 1) / p * p * x t ^ (p - 1) = (x t ^ p) ^ 2 := by
    rw [div_mul_cancel₀ _ hp.ne', ← Real.rpow_add hx, sq, ← Real.rpow_add hx]
    ring_nf
  rw [e] at d
  exact d

/-- How much a three-time contrast can move under bounded timestamp errors. -/
theorem timing_margin {a b d u v w c ε : ℝ} (hc : 0 ≤ c)
    (ha : |u - a| ≤ ε) (hb : |v - b| ≤ ε) (hd : |w - d| ≤ ε) :
    |((v - u) - c * (w - v)) - ((b - a) - c * (d - b))| ≤ 2 * (1 + c) * ε := by
  rw [abs_le] at ha hb hd ⊢
  constructor
  · linarith [mul_le_mul_of_nonneg_left hb.1 hc, mul_le_mul_of_nonneg_left hd.2 hc]
  · linarith [mul_le_mul_of_nonneg_left hb.2 hc, mul_le_mul_of_nonneg_left hd.1 hc]

#print axioms quadratic_readout
#print axioms timing_margin
#print axioms adler_chart
#print axioms countdown
#print axioms wait_quantile
#print axioms wait_gt_iff
#print axioms same_record
#print axioms example_183
#print axioms elapsed
#print axioms coverage_limit
#print axioms transit_scale
#print axioms three_levels
#print axioms identifies_p
#print axioms power_readout
end Grigolini2026.Passage
