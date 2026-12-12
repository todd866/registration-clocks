module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Local recovery and a finite-block renewal bound

Calls to the report channel add one transient emitter. They leave the
active count unchanged. Work in units of inverse competition strength.
The finite occupancy identities and the conditional no-report factors
are inputs from the jump process. They are derived in docs/recovery.md.
-/
public noncomputable section
namespace Recovery

open MeasureTheory

/-- Upward jumps of the active count are one at a time. Instantaneous
activity drift conditional on the current number k of emitters. -/
def drift (h r k x : ℝ) := r*k*(1-x)-x*(x-h)

/-- Rate of pairwise loss is increasing on the active lattice. -/
theorem ordered_loss {h x y : ℝ} (hh : 0 ≤ h) (hx : h ≤ x) (hy : x ≤ y) :
    x*(x-h) ≤ y*(y-h) :=
  mul_le_mul hy (by linarith) (by linarith) (by linarith)

/-- Under common downward jumps and excess deaths of the larger
population, separation cannot grow. -/
theorem excess_death {h x y : ℝ} (hh : 0 ≤ h) (hg : x+h ≤ y) :
    0 ≤ (y-h)-x ∧ (y-h)-x ≤ y-x := by constructor <;> linarith

/-- Ordinary background activation with no relation to the report.
At its mean-field fixed point, activation balances quadratic loss. -/
theorem equilibrium {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x)
    (he : drift 0 r 1 x = 0) : 0 < x ∧ x < 1 := by
  unfold drift at he
  constructor
  · by_contra! e
    have : x = 0 := by linarith
    rw [this] at he
    linarith
  · by_contra! e
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hr.le (show 1-x ≤ 0 by linarith)]

/-- The final singleton-emitter phase. v i is expected occupation time
at active fraction x i until the independent expiration, suppressing
reports. The expiry density is d times that occupancy. -/
theorem last_emitter {ι : Type} [Fintype ι] (x v : ι → ℝ)
    {h d r start finish : ℝ} (hh : 0 ≤ h) (hd : 0 < d) (hr : 0 ≤ r)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hv : ∀ i, 0 ≤ v i)
    (hs : start ≤ 1) (mass : d * ∑ i, v i = 1)
    (expire : finish = d * ∑ i, v i * (1-x i))
    (balance : finish = start - ∑ i, v i * drift h r 1 (x i)) :
    finish ≤ (d+1)/(d+r) := by
  have eq : (∑ i, v i * drift h r 1 (x i)) =
      r * (∑ i, v i * (1-x i)) - ∑ i, v i * (x i*(x i-h)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold drift
    ring
  have loss : (∑ i, v i * (x i*(x i-h))) ≤ ∑ i, v i := by
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨hi,hi'⟩ := hx i
    apply mul_le_of_le_one_right (hv i)
    nlinarith [mul_nonneg hi hh]
  rw [eq] at balance
  apply (le_div_iff₀ (by positivity : 0 < d+r)).mpr
  linarith only [mass, congrArg (fun y => d*y) balance,
    congrArg (fun y => r*y) expire, mul_le_mul_of_nonneg_left hs hd.le,
    mul_le_mul_of_nonneg_left loss hd.le]

def harm : ℕ → ℝ
  | 0 => 0
  | k+1 => harm k + 1/((k:ℝ)+1)

/-- The time for the existing signals to clear is a sum of exponential
holding times, ignoring any later reports. -/
theorem clear_mean {d : ℝ} (m : ℕ → ℝ)
    (hz : m 0 = 0) (step : ∀ k : ℕ, m (k+1) = m k + 1/(((k:ℝ)+1)*d)) (k : ℕ) :
    m k = harm k / d := by
  induction k with
  | zero => simp [hz,harm]
  | succ k ih =>
    rw [step,ih,harm,add_div, div_div]

theorem harm_le (k : ℕ) : harm k ≤ k := by
  induction k with
  | zero => simp [harm]
  | succ k ih =>
    rw [harm, Nat.cast_succ]
    exact add_le_add ih ((div_le_iff₀ (by positivity : 0 < (k:ℝ)+1)).mpr (by simp))

/-- For a fixed suppressed path, w is no report during the part up to
clearance. g is continuation survival from the resulting active count.
z is fresh survival for the shorter remaining horizon, S the full-horizon
reference. The short-time errors have opposite signs. -/
theorem path_error {a t U D w g z S : ℝ}
    (hw : w ≤ 1) (hw' : 1-w ≤ a*U)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (shift : S ≤ z) (delay : z-S ≤ a*U)
    (couple : |g-z| ≤ a*t*D) :
    |w*g-S| ≤ a*U + a*t*D := by
  rw [abs_le] at couple ⊢
  constructor <;> linarith [mul_le_of_le_one_right
    (show 0 ≤ 1-w by linarith) hg', mul_nonneg (show 0 ≤ 1-w by linarith) hg]

/-- Integrate a pathwise error envelope over the actual path measure.
The delay U and inactive fraction D can be dependent. -/
theorem gap_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (U D F : Ω → ℝ)
    {a t u b S : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (iU : Integrable U μ) (iD : Integrable D μ) (iF : Integrable F μ)
    (eu : (∫ ω, U ω ∂μ) ≤ u) (ed : (∫ ω, D ω ∂μ) ≤ b)
    (hp : ∀ ω, |F ω-S| ≤ a*U ω + a*t*D ω) :
    |(∫ ω, F ω ∂μ) - S| ≤ a*u + a*t*b := by
  have hb := integral_mono (iF.sub (integrable_const S)).abs
    ((iU.const_mul a).add (iD.const_mul (a*t))) hp
  have H := (abs_integral_le_integral_abs (μ := μ) (f := fun ω => F ω-S)).trans hb
  rw [integral_sub iF (integrable_const S),integral_const] at H
  simp only [probReal_univ, one_smul] at H
  apply le_trans H
  change (∫ ω, a*U ω + a*t*D ω ∂μ) ≤ _
  rw [integral_add (iU.const_mul a) (iD.const_mul (a*t)), integral_const_mul,
    integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left eu ha)
    (mul_le_mul_of_nonneg_left ed (by positivity))

/-- Turn one-step conditional control into a joint law, without assuming
that the actual gaps are independent. J j is the probability of surviving
all first j thresholds and p j is the reference for the next interval.
The local inequality follows by conditioning on the past. -/
theorem block_bound (J p E : ℕ → ℝ) (hj : J 0 = 1)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (step : ∀ j, |J (j+1)-J j*p j| ≤ E j)
    (n : ℕ) : |J n - ∏ j ∈ Finset.range n, p j| ≤ ∑ j ∈ Finset.range n, E j := by
  induction n with
  | zero => simp [hj]
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have e := abs_sub_le (J (n+1)) (J n * p n) ((∏ j ∈ Finset.range n, p j) * p n)
    rw [← sub_mul, abs_mul, abs_of_nonneg (hp n).1] at e
    rw [add_comm (∑ j ∈ Finset.range n, E j) (E n)]
    exact e.trans (add_le_add (step n)
      ((mul_le_of_le_one_right (abs_nonneg _) (hp n).2).trans ih))

/-- An example of a joint scaling. For d=L and r=L² the expected
unrecovered fraction is at most 1/L at the last emitter's expiry. -/
theorem speed_scale {L : ℝ} (h : 0 < L) : (L+1)/(L+L^2) = 1/L := by
  have : 0 < L+L^2 := by positivity
  field_simp
  ring

/-- A passive recovery signal cannot change the instantaneous report
hazard at the jump. m and q are killed first and second moments of the
active fraction just before the first report, which starts from full
activity. The two derivative hypotheses are the generator at that point. -/
theorem memory_slope {m q : ℝ → ℝ} {a h : ℝ}
    (hm : m 0 = 1) (hq : q 0 = 1)
    (dm : HasDerivAt m (-(1-h)-a) 0)
    (dq : HasDerivAt q ((1-h)*(-2+h)-a) 0) :
    HasDerivAt (fun s => a * (q s / m s)) (-a*(1-h)^2) 0 := by
  have H := (dq.div dm (by rw [hm]; norm_num)).const_mul a
  rw [hm,hq] at H
  convert H using 1
  ring

/-- Nonzero sensitivity for every finite population with at least two
units. The signature is lost for a single reporter. -/
theorem memory_sign {a h : ℝ} (ha : 0 < a) (hh : h < 1) :
    -a*(1-h)^2 < 0 :=
  mul_neg_of_neg_of_pos (neg_neg_of_pos ha) (pow_pos (sub_pos.mpr hh) 2)

/-- The same last-stage balance with the loss term retained. Here
q is the time-averaged quadratic loss, weighted by the expiry density.
x and y are mean active fractions on entry and exit. -/
theorem recovery_window {x y q d r : ℝ} (hd : 0 < d) (hr : 0 ≤ r)
    (hq : 0 ≤ q) (hq' : q ≤ 1)
    (balance : d*(y-x) = r*(1-y)-q) :
    (r+d*x-1)/(d+r) ≤ y ∧ y ≤ (r+d*x)/(d+r) := by
  have h : 0 < d+r := by positivity
  rw [div_le_iff₀ h, le_div_iff₀ h]
  constructor <;> linarith

/-- Only one unit initially active, h=1/N. An emitter with fixed total
contact budget C cannot replenish a macroscopic fraction at fixed d. -/
theorem contact_budget {d C h y : ℝ} (hd : 0 < d) (hc : 0 ≤ C) (hh : 0 ≤ h)
    (bound : y ≤ (C*h+d*h)/(d+C*h)) : y ≤ (1+C/d)*h := by
  apply le_trans bound
  have h1 : 0 < d+C*h := by positivity
  field_simp
  nlinarith [show 0 ≤ C*h^2*d by positivity, show 0 ≤ C^2*h^2 by positivity,
    show 0 ≤ C*h*d by positivity, show 0 ≤ C^2*h by positivity]

/-- A finite error envelope combining the recovery bound with the
large-population competition clock. Its two error sources stay separate. -/
theorem one_gap {autonomous fresh target a t L h : ℝ} {k : ℕ}
    (hl : 0 < L)
    (recov : |autonomous-fresh| ≤ a*(harm k/L)+a*t*((L+1)/(L+L^2)))
    (clock : (fresh-target)^2 ≤ a*(1+t)*(3*h*t)*t) :
    |autonomous-target| ≤ a*(harm k/L)+a*t*(1/L) + Real.sqrt (a*(1+t)*(3*h*t)*t) := by
  rw [speed_scale hl] at recov
  have hc := Real.sqrt_le_sqrt clock
  rw [Real.sqrt_sq_eq_abs] at hc
  exact (abs_sub_le autonomous fresh target).trans (add_le_add recov hc)

/-- A finite-bin test. If P'(t)=a*B(t) and the killed active fraction
B can move no faster than C, averaging over a bin of width w changes
the immediate rate by at most a*C*w. -/
theorem finite_bin {P B : ℝ → ℝ} {a w C : ℝ} (ha : 0 ≤ a) (hw : 0 < w)
    (p0 : P 0 = 0) (flux : ∀ s ∈ Set.Icc 0 w, HasDerivAt P (a * B s) s)
    (speed : ∀ s ∈ Set.Icc 0 w, |B s - B 0| ≤ C*w) :
    |P w / w - a*B 0| ≤ a*C*w := by
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope P (fun t => a*B t) hw
    (fun t ht => (flux t ht).continuousAt.continuousWithinAt)
    (fun t ht => flux t (Set.Ioo_subset_Icc_self ht))
  rw [p0,sub_zero,sub_zero] at he
  rw [← he, ← mul_sub, abs_mul, abs_of_nonneg ha, mul_assoc]
  exact mul_le_mul_of_nonneg_left (speed s (Set.Ioo_subset_Icc_self hs)) ha

/-- Bound the derivative of the killed first moment under at most one
live emitter during the second gap. The report term is -a*x². -/
theorem flux_speed {ι : Type} [Fintype ι] {r a h : ℝ} (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (x k p : ι → ℝ)
    (hx : ∀ i, h ≤ x i ∧ x i ≤ 1) (hk : ∀ i, 0 ≤ k i ∧ k i ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i ≤ 1) :
    |∑ i, p i * (drift h r (k i) (x i) - a*(x i)^2)| ≤ r+1+a := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ i, p i * (r+1+a) := by
      apply Finset.sum_le_sum
      intro i _
      have h0 := hh.trans (hx i).1
      have h1 := (hx i).2
      have p1 : 0 ≤ 1-x i := by linarith
      have w0 : 0 ≤ r*k i*(1-x i) :=
        mul_nonneg (mul_nonneg hr (hk i).1) p1
      have w1 : r*k i*(1-x i) ≤ r :=
        (mul_le_of_le_one_right (mul_nonneg hr (hk i).1) (by linarith)).trans
          (mul_le_of_le_one_right hr (hk i).2)
      have c0 := mul_nonneg h0 (sub_nonneg.mpr (hx i).1)
      have c1 : x i*(x i-h) ≤ 1 := by nlinarith [mul_nonneg h0 hh]
      have a1 := mul_le_of_le_one_right ha (show (x i)^2 ≤ 1 by nlinarith)
      rw [abs_mul,abs_of_nonneg (hp i)]
      apply mul_le_mul_of_nonneg_left _ (hp i)
      unfold drift
      rw [abs_le]
      constructor <;> linarith [mul_nonneg ha (sq_nonneg (x i))]
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (by positivity) hm

/-- A derivative bound on the killed moment supplies the hypothesis
needed in finite_bin. -/
theorem killed_change {B v : ℝ → ℝ} {s w C : ℝ} (hc : 0 ≤ C)
    (hs : s ∈ Set.Icc 0 w)
    (der : ∀ z ∈ Set.Icc 0 w, HasDerivAt B (v z) z)
    (speed : ∀ z ∈ Set.Icc 0 w, |v z| ≤ C) : |B s-B 0| ≤ C*w := by
  rcases hs.1.eq_or_lt with e|e
  · rw [← e,sub_self,abs_zero]
    exact mul_nonneg hc (hs.1.trans hs.2)
  have sub : Set.Icc 0 s ⊆ Set.Icc 0 w := Set.Icc_subset_Icc le_rfl hs.2
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope B v e
    (fun t ht => (der t (sub ht)).continuousAt.continuousWithinAt)
    (fun t ht => der t (sub (Set.Ioo_subset_Icc_self ht)))
  have H := speed z (sub (Set.Ioo_subset_Icc_self hz))
  rw [he,sub_zero,abs_div,abs_of_pos e] at H
  exact ((div_le_iff₀ e).mp H).trans (mul_le_mul_of_nonneg_left hs.2 hc)

/-- A later observation can be arbitrarily different relative to a
disappearing bin even when absolute probability errors are small. -/
theorem resolved {p q h₁ h₂ w δ : ℝ} (hw : 0 < w)
    (hp : |p/w - h₁| ≤ δ) (hq : |q/w - h₂| ≤ δ)
    (sep : 2*δ < h₁-h₂) : q < p := by
  rw [abs_le] at hp hq
  exact (div_lt_div_iff_of_pos_right hw).mp (by linarith)

#print axioms ordered_loss
#print axioms excess_death
#print axioms equilibrium
#print axioms last_emitter
#print axioms clear_mean
#print axioms harm_le
#print axioms path_error
#print axioms gap_bound
#print axioms block_bound
#print axioms speed_scale
#print axioms memory_slope
#print axioms memory_sign
#print axioms recovery_window
#print axioms contact_budget
#print axioms one_gap
#print axioms finite_bin
#print axioms flux_speed
#print axioms killed_change
#print axioms resolved
end Recovery
