import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Set Filter MeasureTheory Real
namespace PrimeWindow

/-! A finite-window constraint on adaptive products of oscillator gates.
The phase at x is 2*w*x + 2*b - π. Set w = log p / 2 and b = (θ p + π) / 2.
The active set may depend arbitrarily on x, with integrable output.
No equidistribution, probability, or independence assumption is needed. -/

def loss (y : ℝ) := (-2 : ℝ) * log (sin y)

theorem phase_gate (ω θ x : ℝ) :
    sin (ω/2 * x + (θ+π)/2)^2 = (1+cos (ω*x+θ))/2 := by
  rw [show ω/2*x + (θ+π)/2 = (ω*x+θ)/2 + π/2 by ring, sin_add_pi_div_two]
  linarith [show cos (ω*x+θ) = 2*cos ((ω*x+θ)/2)^2-1 by
    rw [← cos_two_mul, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]]

theorem nonneg_loss (y : ℝ) : 0 ≤ loss y := by
  unfold loss
  have hh := log_nonpos (abs_nonneg (sin y)) (abs_sin_le_one y)
  rw [log_abs] at hh
  linarith

theorem integrable_loss (a b : ℝ) : IntervalIntegrable loss volume a b :=
  intervalIntegrable_log_sin.const_mul (-2)

theorem period_loss : Function.Periodic loss π := by
  intro x
  simp only [loss, sin_add_pi, log_neg_eq_log]

theorem mean_loss : (∫ y in 0..π, loss y) = π * log 4 := by
  unfold loss
  rw [intervalIntegral.integral_const_mul, integral_log_sin_zero_pi,
    show (4 : ℝ) = 2^2 by norm_num, log_pow]
  push_cast
  ring

theorem cover_loss (a d : ℝ) (hd : 0 ≤ d) :
    (∫ y in a..a+d, loss y) ≤ (d+π)*log 4 := by
  let n := ⌈d/π⌉
  have hin : d ≤ (n:ℝ)*π := (div_le_iff₀ pi_pos).mp (Int.le_ceil _)
  have hout : (n:ℝ)*π < d+π := by
    have h := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (d/π)) pi_pos
    rw [add_mul, div_mul_cancel₀ _ pi_pos.ne', one_mul] at h
    exact h
  have sub : a+d ≤ a+n • π := by
    rw [zsmul_eq_mul]
    exact add_le_add_right hin a
  refine (intervalIntegral.integral_mono_interval (le_refl a) (by linarith : a ≤ a+d)
    sub (Filter.Eventually.of_forall fun x => nonneg_loss x) (integrable_loss _ _)).trans ?_
  rw [period_loss.intervalIntegral_add_zsmul_eq n a integrable_loss,
    period_loss.intervalIntegral_add_eq a 0, zero_add, mean_loss, zsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hout.le (log_nonneg (by norm_num))

theorem affine_integrable {w : ℝ} (hw : 0 < w) (b s t : ℝ) :
    IntervalIntegrable (fun x => loss (w*x+b)) volume s t := by
  have h := ((integrable_loss (w*s+b) (w*t+b)).comp_add_right b).comp_mul_left (c := w)
  simpa only [add_sub_cancel_right, mul_div_cancel_left₀ _ hw.ne'] using h

theorem one_window {w : ℝ} (hw : 0 < w) (b s P : ℝ) (hP : 0 < P) :
    (∫ x in s..s+P, loss (w*x+b)) ≤ (P+π/w)*log 4 := by
  rw [intervalIntegral.integral_comp_mul_add loss hw.ne' b, smul_eq_mul,
    show w*(s+P)+b = w*s+b+w*P by ring]
  refine (mul_le_mul_of_nonneg_left (cover_loss (w*s+b) (w*P) (by positivity))
    (inv_nonneg.mpr hw.le)).trans ?_
  exact le_of_eq (by field_simp)

theorem positive_ae {w : ℝ} (hw : 0 < w) (b : ℝ) :
    ∀ᵐ x : ℝ, 0 < sin (w*x+b)^2 := by
  rw [ae_iff]
  refine measure_mono_null (t := Set.range (fun n : ℤ => (n*π-b)/w)) ?_
    ((Set.countable_range _).measure_zero volume)
  intro x hx
  change ¬ 0 < sin (w*x+b)^2 at hx
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp (not_not.mp fun h => hx (sq_pos_of_ne_zero h))
  exact ⟨n, by dsimp; rw [hn, add_sub_cancel_right, mul_div_cancel_left₀ _ hw.ne']⟩

variable (w b : ℕ → ℝ) (U : Finset ℕ)

def value (A : Finset ℕ) (x : ℝ) := ∏ i ∈ A, sin (w i*x+b i)^2

theorem subset_gate (A : Finset ℕ) (h : A ⊆ U) (x : ℝ) : value w b U x ≤ value w b A x := by
  unfold value
  rw [← Finset.prod_sdiff h]
  refine mul_le_of_le_one_left (Finset.prod_nonneg fun i _ => sq_nonneg _) ?_
  exact Finset.prod_le_one₀ (fun i _ => sq_nonneg _) fun i _ => by
    nlinarith [abs_le.mp (abs_sin_le_one (w i*x+b i)) |>.1,
      abs_le.mp (abs_sin_le_one (w i*x+b i)) |>.2]

theorem tangent (B x : ℝ) (hx : ∀ i ∈ U, 0 < sin (w i*x+b i)^2) :
    (B+1) - (∑ i ∈ U, loss (w i*x+b i)) ≤ exp B * value w b U x := by
  have hp : 0 < value w b U x := Finset.prod_pos hx
  have h := log_le_sub_one_of_pos (mul_pos (exp_pos B) hp)
  rw [log_mul (exp_pos B).ne' hp.ne', log_exp] at h
  have e : log (value w b U x) = -(∑ i ∈ U, loss (w i*x+b i)) := by
    unfold value
    rw [Real.log_prod (fun i hi => (hx i hi).ne'), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [log_pow, loss]
    push_cast
    ring
  rw [e] at h
  linarith

/-- If the integral over *one* interval is no larger than P exp(-B), a finite
pool must pay at least B in summed log loss, even under adaptive recruitment. -/
theorem recruitment {s P B : ℝ} (hP : 0 < P)
    (hw : ∀ i ∈ U, 0 < w i) (A : ℝ → Finset ℕ)
    (hA : ∀ x ∈ Icc s (s+P), A x ⊆ U)
    (hf : IntervalIntegrable (fun x => value w b (A x) x) volume s (s+P))
    (mass : (∫ x in s..s+P, value w b (A x) x) ≤ P * exp (-B)) :
    P*B ≤ ∑ i ∈ U, (P+π/w i)*log 4 := by
  let L := fun (i : ℕ) (x : ℝ) => loss (w i*x+b i)
  have li : ∀ i ∈ U, IntervalIntegrable (L i) volume s (s+P) :=
    fun i hi => affine_integrable (hw i hi) _ _ _
  have lis : IntervalIntegrable (fun x => ∑ i ∈ U, L i x) volume s (s+P) := by
    rw [show (fun x => ∑ i ∈ U, L i x) = ∑ i ∈ U, L i by ext x; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum U li
  have ae : ∀ᵐ x : ℝ, ∀ i ∈ U, 0 < sin (w i*x+b i)^2 :=
    (ae_ball_iff U.countable_toSet).mpr fun i hi => positive_ae (hw i hi) (b i)
  have est := intervalIntegral.integral_mono_ae_restrict (show s ≤ s+P by linarith)
    ((intervalIntegrable_const (c := B+1)).sub lis) (hf.const_mul (exp B)) (by
      filter_upwards [ae_restrict_of_ae ae, ae_restrict_mem measurableSet_Icc] with x hx hxs
      exact (tangent w b U B x hx).trans
        (mul_le_mul_of_nonneg_left (subset_gate w b U (A x) (hA x hxs) x) (exp_pos B).le))
  rw [intervalIntegral.integral_sub intervalIntegrable_const lis,
    intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
    intervalIntegral.integral_finsetSum li, intervalIntegral.integral_const_mul] at est
  have hi := est.trans (mul_le_mul_of_nonneg_left mass (exp_pos B).le)
  rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, exp_zero, mul_one] at hi
  refine le_trans ?_ (Finset.sum_le_sum (s := U) (fun i h => one_window (hw i h) (b i) s P hP))
  dsimp [L] at hi
  linarith



/-- With a uniform lower frequency, the window union count must grow at
least linearly in minus the logarithm of the mean clock rate. -/
theorem union_bound {P B m : ℝ} (hm : 0 < m)
    (hw : ∀ i ∈ U, m ≤ w i)
    (h : P*B ≤ ∑ i ∈ U, (P+π/w i)*log 4) :
    P*B ≤ U.card * ((P+π/m)*log 4) := by
  calc
    P*B ≤ _ := h
    _ ≤ ∑ _i ∈ U, (P+π/m)*log 4 := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (add_le_add_right (div_le_div_of_nonneg_left
        pi_pos.le hm (hw i hi)) _) (log_nonneg (by norm_num))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Excess log loss over the cut R. -/
def excess (R y : ℝ) := max 0 (loss y - R)

theorem excess_int {ω : ℝ} (h : 0 < ω) (d R s t : ℝ) :
    IntervalIntegrable (fun x => excess R (ω*x+d)) volume s t := by
  have hi := (affine_integrable h d s t).sub (intervalIntegrable_const (c := R))
  have eq : (fun x => excess R (ω*x+d)) =
      (fun x => (loss (ω*x+d)-R+|loss (ω*x+d)-R|)/2) := by
    ext x
    unfold excess
    rcases le_total 0 (loss (ω*x+d)-R) with hp|hp
    · rw [max_eq_right hp, abs_of_nonneg hp]; ring
    · rw [max_eq_left hp, abs_of_nonpos hp]; ring
  rw [eq]
  exact (hi.add hi.abs).div_const 2

theorem cap {R D x : ℝ} (hR : 0 ≤ R) (A : Finset ℕ) (hs : A ⊆ U) (hd : A.card ≤ D) :
    (∑ i ∈ A, loss (w i*x+b i)) ≤ D*R + ∑ i ∈ U, excess R (w i*x+b i) := by
  refine le_trans (b := ∑ i ∈ A, (R+excess R (w i*x+b i))) ?_ ?_
  · exact Finset.sum_le_sum fun i _ => by
      unfold excess
      linarith [le_max_right (0:ℝ) (loss (w i*x+b i)-R)]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hd hR)
    (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => le_max_left _ _)

/-- The simultaneous count D can be smaller than the pool size.
This inequality holds for every cut R. It charges rare large losses separately. -/
theorem concurrent {s P B D R : ℝ} (hP : 0 < P) (hR : 0 ≤ R)
    (hw : ∀ i ∈ U, 0 < w i) (A : ℝ → Finset ℕ)
    (hA : ∀ x ∈ Icc s (s+P), A x ⊆ U) (hd : ∀ x ∈ Icc s (s+P), (A x).card ≤ D)
    (hf : IntervalIntegrable (fun x => value w b (A x) x) volume s (s+P))
    (mass : (∫ x in s..s+P, value w b (A x) x) ≤ P * exp (-B)) :
    P*B ≤ P*D*R + ∑ i ∈ U, ∫ x in s..s+P, excess R (w i*x+b i) := by
  let L := fun (i : ℕ) (x : ℝ) => excess R (w i*x+b i)
  have li : ∀ i ∈ U, IntervalIntegrable (L i) volume s (s+P) :=
    fun i hi => excess_int (hw i hi) _ _ _ _
  have lis : IntervalIntegrable (fun x => ∑ i ∈ U, L i x) volume s (s+P) := by
    rw [show (fun x => ∑ i ∈ U, L i x) = ∑ i ∈ U, L i by ext x; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum U li
  have ae : ∀ᵐ x : ℝ, ∀ i ∈ U, 0 < sin (w i*x+b i)^2 :=
    (ae_ball_iff U.countable_toSet).mpr fun i hi => positive_ae (hw i hi) (b i)
  have est := intervalIntegral.integral_mono_ae_restrict (show s ≤ s+P by linarith)
    ((intervalIntegrable_const (c := B+1-D*R)).sub lis) (hf.const_mul (exp B)) (by
      filter_upwards [ae_restrict_of_ae ae, ae_restrict_mem measurableSet_Icc] with x hx hxs
      refine le_trans ?_ (tangent w b (A x) B x (fun i hi => hx i (hA x hxs hi)))
      dsimp [L]
      linarith [cap w b U (x := x) hR (A x) (hA x hxs) (hd x hxs)])
  rw [intervalIntegral.integral_sub intervalIntegrable_const lis,
    intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
    intervalIntegral.integral_finsetSum li, intervalIntegral.integral_const_mul] at est
  have hi := est.trans (mul_le_mul_of_nonneg_left mass (exp_pos B).le)
  rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, exp_zero, mul_one] at hi
  dsimp [L] at hi
  linarith


end PrimeWindow

#print axioms PrimeWindow.phase_gate
#print axioms PrimeWindow.nonneg_loss
#print axioms PrimeWindow.integrable_loss
#print axioms PrimeWindow.period_loss
#print axioms PrimeWindow.mean_loss
#print axioms PrimeWindow.cover_loss
#print axioms PrimeWindow.affine_integrable
#print axioms PrimeWindow.one_window
#print axioms PrimeWindow.positive_ae
#print axioms PrimeWindow.subset_gate
#print axioms PrimeWindow.tangent
#print axioms PrimeWindow.recruitment
#print axioms PrimeWindow.union_bound
#print axioms PrimeWindow.excess_int
#print axioms PrimeWindow.cap
#print axioms PrimeWindow.concurrent
