module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Two clocks, one first wait

At a fixed horizon H, p0 and p1 denote the probabilities of exactly
zero and one event from a fresh start. We compare the renewal integral
with the deterministic-intensity Poisson formula without fitting a rate.
See docs/relay.md for the stochastic construction and its assumptions.
-/
public noncomputable section
namespace Relay
open Real Set MeasureTheory

def quiet (a t : ℝ) := Real.exp (-a * Real.log (1+t))
def resetOne (a H s : ℝ) := a * quiet a s * quiet a (H-s) / (1+s)
def ageOne (a H s : ℝ) := a * quiet a H / (1+s)
def renewed (a H : ℝ) := ∫ s in (0 : ℝ)..H, resetOne a H s
def poisson (p : ℝ) := -p * log p

theorem lomax (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    quiet a t = (1+t) ^ (-a) := by
  rw [Real.rpow_def_of_pos (by positivity : 0 < 1+t)]
  unfold quiet
  rw [mul_comm]

theorem poisson_zero_one (u : ℝ) :
    poisson (exp (-u)) = u*exp (-u) := by
  rw [poisson,log_exp]
  ring

/-- The conditional log-clock wait is dilated by 1 + age. -/
theorem dilate (a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    quiet a (s+t) / quiet a s = quiet a (t/(1+s)) := by
  unfold quiet
  rw [← Real.exp_sub, ← mul_sub, ← Real.log_div (by positivity) (by positivity)]
  have h : (1+(s+t))/(1+s) = 1+t/(1+s) := by
    have hp : 0 < 1+s := by positivity
    field_simp
    ring
  rw [h]

theorem quiet_slope {a t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (quiet a) (-a * quiet a t / (1+t)) t := by
  have hp : 0 < 1+t := by positivity
  have D := ((((hasDerivAt_id' t).const_add 1).log hp.ne').const_mul (-a)).exp
  convert D using 1
  · rfl
  · unfold quiet
    ring

theorem inside {a H s : ℝ} (ha : 0 < a) (hs : 0 < s) (hu : s < H) :
    resetOne a H s < ageOne a H s := by
  have hh : 0 < H := hs.trans hu
  have p : 0 < 1+(H-s) := by linarith
  have big : 1+H < (1+s)*(1+(H-s)) := by nlinarith [mul_pos hs (sub_pos.mpr hu)]
  unfold resetOne ageOne
  apply (div_lt_div_iff_of_pos_right (by positivity : 0 < 1+s)).mpr
  rw [mul_assoc]
  apply mul_lt_mul_of_pos_left _ ha
  unfold quiet
  rw [← Real.exp_add, ← mul_add, ← Real.log_mul (by positivity) p.ne']
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left
    (Real.log_lt_log (by positivity) big) (neg_lt_zero.mpr ha))

theorem quiet_cont {a t : ℝ} (ht : 0 ≤ t) : ContinuousAt (quiet a) t :=
  (quiet_slope ht).continuousAt

theorem age_cont (a H : ℝ) : ContinuousOn (ageOne a H) (Icc 0 H) := by
  intro s hs
  have hp : 0 < 1+s := by linarith [hs.1]
  exact (continuousAt_const.div (continuousAt_const.add continuousAt_id) hp.ne').continuousWithinAt

theorem reset_cont (a H : ℝ) : ContinuousOn (resetOne a H) (Icc 0 H) := by
  intro s hs
  have hp : 0 < 1+s := by linarith [hs.1]
  have D : ContinuousAt (fun x => quiet a (H-x)) s :=
    (quiet_cont (sub_nonneg.mpr hs.2)).comp (f := fun x => H-x)
      (continuousAt_const.sub continuousAt_id)
  exact (((continuousAt_const.mul (quiet_cont hs.1)).mul D).div
    (continuousAt_const.add continuousAt_id) hp.ne').continuousWithinAt

theorem age_integral {H : ℝ} (a : ℝ) (hh : 0 < H) :
    (∫ s in (0:ℝ)..H, ageOne a H s) = poisson (quiet a H) := by
  have d : ∀ s ∈ uIcc (0:ℝ) H, HasDerivAt
      (fun z => a * quiet a H * log (1+z)) (ageOne a H s) s := by
    rw [uIcc_of_le hh.le]
    intro s hs
    have hp : 0 < 1+s := by linarith [hs.1]
    have D := (((hasDerivAt_id' s).const_add 1).log hp.ne').const_mul (a*quiet a H)
    convert D using 1
    unfold ageOne
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d
    ((age_cont a H).intervalIntegrable_of_Icc hh.le)]
  simp only [poisson,quiet,log_exp,add_zero,log_one]
  ring

/-- The one-count inequality is strict for every positive horizon and
positive exponent, with exactly the same zero-count probability. -/
theorem count_separation {H a : ℝ} (ha : 0 < a) (hh : 0 < H) :
    renewed a H < poisson (quiet a H) := by
  rw [← age_integral a hh, renewed]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hh (reset_cont a H) (age_cont a H)
  · intro x hx
    rcases hx.2.eq_or_lt with h|h
    · subst x
      simp [resetOne,ageOne,quiet]
    · exact (inside ha hx.1 h).le
  · exact ⟨H/2, ⟨by linarith,by linarith⟩, inside ha (by linarith) (by linarith)⟩


/-- One Poisson rate gives equality. A mixture can give a deficit
with no renewal at all. The tangent inequality below handles variable
zero-report probabilities z and their mean p. -/
theorem poisson_tangent {p z : ℝ} (hp : 0 < p) (hz : 0 < z) :
    poisson z ≤ poisson p - (1+log p)*(z-p) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hp hz)
  rw [Real.log_div hp.ne' hz.ne'] at h
  have H := mul_le_mul_of_nonneg_right h hz.le
  rw [sub_mul (p/z) 1 z, div_mul_cancel₀ p hz.ne'] at H
  unfold poisson
  linarith

theorem mixed_poisson {ι : Type} [Fintype ι] (w z : ι → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 < z i) (hp : 0 < p)
    (norm : ∑ i, w i = 1) (avg : ∑ i, w i*z i = p) :
    ∑ i, w i * poisson (z i) ≤ poisson p := by
  calc
    _ ≤ ∑ i, w i * (poisson p - (1+log p)*(z i-p)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (poisson_tangent hp (hz i)) (hw i)
    _ = ∑ i, (w i * poisson p - (1+log p)*(w i*z i-w i*p)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          Finset.sum_sub_distrib, ← Finset.sum_mul, norm, avg]
      ring

/-- A maximum of path times is bounded through the sum of exponential
moments. T is in link-time units. No independence between paths is used. -/
theorem max_tangent {T M : ℝ} (hm : 0 < M) :
    T ≤ 2*log M + 2*(exp (T/2)/M - 1) := by
  have e := Real.add_one_le_exp (T/2-log M)
  rw [Real.exp_sub, Real.exp_log hm] at e
  linarith

theorem mean_clearance {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (T : Ω → ℝ) {M : ℝ} (hm : 0 < M)
    (ht : Integrable T μ) (he : Integrable (fun w => exp (T w / 2)) μ)
    (bound : (∫ w, exp (T w/2) ∂μ) ≤ M) :
    (∫ w, T w ∂μ) ≤ 2*log M := by
  have h1 : Integrable (fun w => exp (T w/2) / M - 1) μ :=
    (he.div_const M).sub (integrable_const 1)
  have H := integral_mono ht
    ((integrable_const (2*log M)).add (h1.const_mul 2))
    (fun w => max_tangent (T := T w) hm)
  apply H.trans
  change (∫ w, 2*log M + 2*(exp (T w/2)/M - 1) ∂μ) ≤ _
  rw [integral_add (integrable_const _) (h1.const_mul _),integral_const,
    integral_const_mul,integral_sub (he.div_const M) (integrable_const _),
    integral_const,integral_div]
  simp only [probReal_univ, one_smul]
  linarith [(div_le_one hm).mpr bound]

/-- Sum the delivery probabilities of all distance shells when each
shell has at most six vertices. -/
theorem shell_sum (m b : ℕ → ℝ) (k : ℕ) {t : ℝ}
    (hm : ∀ j, m j ≤ 6) (hb : ∀ j, 0 ≤ b j)
    (h : ∑ j ∈ Finset.range k, b j ≤ t) :
    ∑ j ∈ Finset.range k, m j * b j ≤ 6*t := by
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 6))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hm j) (hb j)


/-- There are at most 2N initial directed messages, at most N target
paths per message, and a path of length at most twice the height of a
perfect binary tree. At tilt 1/2 the moment factor per link is two. -/
theorem routing_budget {n : ℝ} (hn : 2 ≤ n) (depth : ℕ)
    (hd : (2:ℝ)^depth ≤ n) :
    (2*n)*n*2^(2*depth) ≤ n^5 := by
  rw [Nat.mul_comm 2 depth, pow_mul]
  have hn0 : 0 < n := by linarith
  calc
    _ ≤ (2*n)*n*n^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hd 2) (by positivity)
    _ = 2*n^4 := by ring
    _ ≤ n*n^4 := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by ring

/-- U is mean clearance in physical link units. All nodes are visited
and a lasting loss must follow an inhibition during clearance. -/
theorem branch_error {n a c t U D actual fresh : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (clear : U ≤ 2*log (n^5)) (lost : D ≤ c*U)
    (path : |actual-fresh| ≤ a*(c*U) + a*t*D) :
    |actual-fresh| ≤ 10*a*(1+t)*c*log n := by
  rw [Real.log_pow] at clear
  norm_num at clear
  apply path.trans
  calc
    _ ≤ a*(c*U) + a*t*(c*U) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left lost (by positivity))
    _ = a*(1+t)*c*U := by ring
    _ ≤ a*(1+t)*c*(2*(5*log n)) :=
      mul_le_mul_of_nonneg_left clear (by positivity)
    _ = _ := by ring

/-- A common report proposal changes the records only if it lands
between the two active fractions. In the comb, delay limits the
expected number reached. h = 1/N. -/
theorem comb_error {a H c h count delivered split ε : ℝ}
    (ha : 0 ≤ a) (hH : 0 ≤ H) (hc : 0 < c) (hh : 0 ≤ h)
    (calls : count ≤ a*H)
    (visits : delivered ≤ count*(6*(H/c)))
    (mismatch : split ≤ a*H*(ε+h*delivered)) :
    split ≤ a*H*(ε+6*a*H^2*h/c) := by
  apply mismatch.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add le_rfl
  calc
    _ ≤ h*(a*H*(6*(H/c))) := mul_le_mul_of_nonneg_left
      (visits.trans (mul_le_mul_of_nonneg_right calls (by positivity))) hh
    _ = _ := by ring

open Filter Topology in
/-- With rate c = 1/sqrt(N) the available physical time is long enough
for tree propagation but too short to span the comb. -/
theorem both_scales :
    Tendsto (fun n : ℝ => (log n / Real.sqrt n, 1 / Real.sqrt n)) atTop
      (𝓝 ((0:ℝ), (0:ℝ))) := by
  have h : Tendsto (fun n : ℝ => log n / Real.sqrt n) atTop (𝓝 0) := by
    simp only [Real.sqrt_eq_rpow]
    exact (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have q : Tendsto (fun n : ℝ => 1 / Real.sqrt n) atTop (𝓝 0) := by
    simp only [one_div]
    exact Real.tendsto_sqrt_atTop.inv_tendsto_atTop
  exact h.prodMk_nhds q

/-- Once the combined absolute errors are smaller than the limiting
separation, the ordering of the finite one-count probabilities follows. -/
theorem separated {a H branch comb e b : ℝ}
    (hb : |branch-renewed a H| ≤ b)
    (hc : |comb-poisson (quiet a H)| ≤ e)
    (gap : b+e < poisson (quiet a H)-renewed a H) : branch < comb := by
  rw [abs_le] at hb hc
  linarith

/-- Delayed reset after d units of a probe of width u, with d ≤ u.
This is the proposed limiting survival for the second interval only. -/
def lagged (a s d u : ℝ) := quiet a (s+d) * quiet a (u-d) / quiet a s

theorem quiet_product {s t : ℝ} (a : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    quiet a s * quiet a t = exp (-a * log ((1+s)*(1+t))) := by
  unfold quiet
  rw [← Real.exp_add, ← mul_add, Real.log_mul (by positivity) (by positivity)]

theorem crossover_identity (s d u : ℝ) :
    (1+(s+d))*(1+(u-d)) - (1+u)*(1+s) = d*(u-s-d) := by ring

/-- Before the crossing the delayed rule gives fewer quiet second intervals. -/
theorem below_reset {a s d u : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hd : 0 < d)
    (he : s+d < u) : lagged a s d u < quiet a u := by
  have hu : 0 < u := by linarith
  have hdu : 0 ≤ u-d := by linarith
  have hx : (1+u)*(1+s) < (1+(s+d))*(1+(u-d)) := by
    linarith [crossover_identity s d u,mul_pos hd (show 0 < u-s-d by linarith)]
  unfold lagged
  rw [div_lt_iff₀ (by unfold quiet; positivity : 0 < quiet a s),
    quiet_product a (by linarith : 0 ≤ s+d) hdu,quiet_product a hu.le hs]
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left
    (Real.log_lt_log (by positivity) hx) (neg_lt_zero.mpr ha))

theorem on_reset {a s d : ℝ} :
    lagged a s d (s+d) = quiet a (s+d) := by
  unfold lagged
  rw [add_sub_cancel_right]
  exact mul_div_cancel_right₀ _ (by unfold quiet; positivity)

/-- After the crossing delayed recovery produces more quiet second intervals. -/
theorem above_reset {a s d u : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hd : 0 < d)
    (hu : d ≤ u) (he : u < s+d) : quiet a u < lagged a s d u := by
  have hdu := sub_nonneg.mpr hu
  have hx : (1+(s+d))*(1+(u-d)) < (1+u)*(1+s) := by
    linarith [crossover_identity s d u,
      mul_neg_of_pos_of_neg hd (show u-s-d < 0 by linarith)]
  unfold lagged
  rw [lt_div_iff₀ (by unfold quiet; positivity : 0 < quiet a s),
    quiet_product a (by linarith : 0 ≤ s+d) hdu,quiet_product a (hd.le.trans hu) hs]
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left
    (Real.log_lt_log (by positivity) hx) (neg_lt_zero.mpr ha))

#print axioms lomax
#print axioms poisson_zero_one
#print axioms dilate
#print axioms quiet_slope
#print axioms inside
#print axioms quiet_cont
#print axioms age_cont
#print axioms reset_cont
#print axioms age_integral
#print axioms count_separation
#print axioms poisson_tangent
#print axioms mixed_poisson
#print axioms max_tangent
#print axioms mean_clearance
#print axioms shell_sum
#print axioms routing_budget
#print axioms branch_error
#print axioms comb_error
#print axioms both_scales
#print axioms separated
#print axioms quiet_product
#print axioms crossover_identity
#print axioms below_reset
#print axioms on_reset
#print axioms above_reset
end Relay
