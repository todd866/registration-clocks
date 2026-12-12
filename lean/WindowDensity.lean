import PrimeWindow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! How long must many oscillators actually participate?
We bound the integrated excess of the log loss, then use it on
arbitrarily selected measurable portions of the same time window. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace PrimeWindow

theorem compress {R : ℝ} (hR : 0 ≤ R) {x : ℝ} (hx : x ∈ Icc 0 (π/2)) :
    excess R (exp (-R/2)*x) ≤ loss x := by
  let a := exp (-R/2)
  have ha : 0 < a := exp_pos _
  have hu : a ≤ 1 := exp_le_one_iff.mpr (by linarith)
  rcases hx.1.eq_or_lt with h | h
  · subst x
    simpa [excess, loss] using hR
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi h (by linarith [hx.2, pi_pos])
  have hc : a * sin x ≤ sin (a*x) := by
    simpa using strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_refl (0:ℝ), pi_pos.le⟩
      ⟨h.le, show x ≤ π by linarith [hx.2, pi_pos]⟩ (sub_nonneg.mpr hu) ha.le (by ring)
  have hl := log_le_log (mul_pos ha hs) hc
  rw [log_mul ha.ne' hs.ne', show log a = -R/2 from log_exp _] at hl
  apply max_le (nonneg_loss x)
  change -2 * log (sin (a*x)) - R ≤ -2 * log (sin x)
  linarith

theorem off_peak {R : ℝ} (hR : 0 ≤ R) {x : ℝ}
    (hx : x ∈ Icc (exp (-R/2)*(π/2)) (π/2)) : excess R x = 0 := by
  have h := le_sin_mul (exp_pos (-R/2)).le (exp_le_one_iff.mpr (by linarith))
  rw [mul_comm] at h
  have hs := h.trans (sin_le_sin_of_le_of_le_pi_div_two
    (by have := pi_div_two_pos; exact le_trans (by linarith) (show 0 ≤ exp (-R/2)*(π/2) by positivity))
    hx.2 hx.1)
  have hl := log_le_log (exp_pos _) hs
  rw [log_exp] at hl
  exact max_eq_left (by unfold loss; linarith)

theorem full_int (R s t : ℝ) : IntervalIntegrable (excess R) volume s t := by
  simpa using excess_int (show (0:ℝ)<1 by norm_num) 0 R s t

theorem half_tail {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in (0:ℝ)..π/2, excess R x) ≤ exp (-R/2) * (∫ x in (0:ℝ)..π/2, loss x) := by
  let a := exp (-R/2)
  have ha : 0 < a := exp_pos _
  have hu : a ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h : a*(π/2) ≤ π/2 := mul_le_of_le_one_left pi_div_two_pos.le hu
  have zero : (∫ x in a*(π/2)..π/2, excess R x) = 0 := by
    have eq : EqOn (excess R) (fun _ => (0:ℝ)) (uIcc (a*(π/2)) (π/2)) := by
      rw [uIcc_of_le h]
      exact fun _ hx => off_peak hR hx
    rw [intervalIntegral.integral_congr eq]
    simp
  have hi : IntervalIntegrable (fun x => excess R (a*x)) volume 0 (π/2) := by
    simpa using excess_int ha 0 R 0 (π/2)
  have bound := intervalIntegral.integral_mono_on pi_div_two_pos.le hi
    (integrable_loss _ _) (fun _ h => compress hR h)
  rw [← intervalIntegral.integral_add_adjacent_intervals (full_int R 0 (a*(π/2))) (full_int R _ _),
    zero, add_zero]
  have changeVar := intervalIntegral.smul_integral_comp_mul_left (excess R)
    (a := 0) (b := π/2) a
  rw [mul_zero, smul_eq_mul] at changeVar
  rw [← changeVar]
  exact mul_le_mul_of_nonneg_left bound ha.le

theorem reflect_integral (f : ℝ → ℝ) (hf : ∀ x, f (π-x) = f x)
    (hi : ∀ s t, IntervalIntegrable f volume s t) :
    (∫ x in (0:ℝ)..π, f x) = 2 * ∫ x in (0:ℝ)..π/2, f x := by
  have h := intervalIntegral.integral_comp_sub_left f (a := 0) (b := π/2) π
  simp only [hf, sub_zero, show π - π/2 = π/2 by ring] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (π/2)) (hi _ _), ← h, two_mul]

theorem period_tail {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in (0:ℝ)..π, excess R x) ≤ π * (log 4 * exp (-R/2)) := by
  rw [reflect_integral _ (fun x => by simp [excess, loss, sin_pi_sub]) (full_int R)]
  have h := mean_loss
  rw [reflect_integral _ (fun x => by simp [loss, sin_pi_sub]) integrable_loss] at h
  linarith [half_tail hR, congrArg (fun z => exp (-R/2)*z) h]

theorem window_tail {R w : ℝ} (hR : 0 ≤ R) (hw : 0 < w) (b s P : ℝ) (hP : 0 < P) :
    (∫ x in s..s+P, excess R (w*x+b)) ≤ (P+π/w)*(log 4 * exp (-R/2)) := by
  let a := w*s+b
  let d := w*P
  let n := ⌈d/π⌉
  have hd : 0 < d := mul_pos hw hP
  have hin : d ≤ (n:ℝ)*π := (div_le_iff₀ pi_pos).mp (Int.le_ceil _)
  have hn : 0 ≤ (n:ℝ) := by nlinarith [pi_pos]
  have hout : (n:ℝ)*π < d+π := by
    have h := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (d/π)) pi_pos
    rw [add_mul, div_mul_cancel₀ _ pi_pos.ne', one_mul] at h
    exact h
  have sub : a+d ≤ a+n • π := by
    rw [zsmul_eq_mul]
    exact add_le_add_right hin a
  have hper : Function.Periodic (excess R) π := by
    intro t
    simp only [excess, period_loss t]
  have bound := intervalIntegral.integral_mono_interval (le_refl a) (by linarith : a ≤ a+d)
    sub (Filter.Eventually.of_forall fun x => show 0 ≤ excess R x from le_max_left _ _)
    (full_int R _ _)
  rw [hper.intervalIntegral_add_zsmul_eq n a (full_int R),
    hper.intervalIntegral_add_eq a 0, zero_add, zsmul_eq_mul] at bound
  have est := bound.trans (mul_le_mul_of_nonneg_left (period_tail hR) hn)
  rw [← mul_assoc] at est
  have total := est.trans (mul_le_mul_of_nonneg_right hout.le
    (mul_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 4)) (exp_pos _).le))
  rw [intervalIntegral.integral_comp_mul_add (excess R) hw.ne' b, smul_eq_mul,
    show w*(s+P)+b = a+d by dsimp [a,d]; ring]
  refine (mul_le_mul_of_nonneg_left total (inv_nonneg.mpr hw.le)).trans ?_
  exact le_of_eq (by dsimp [d]; field_simp)

variable (w b : ℕ → ℝ) (U : Finset ℕ)
def poolTime (P : ℝ) := ∑ i ∈ U, (P+π/w i)

/-- A bound on any integrable lower estimate of the positive part of
T + 1 - R times the active count. T and R are free parameters. -/
theorem deficit {s P B T R : ℝ} (hP : 0 < P) (hR : 0 ≤ R)
    (hw : ∀ i ∈ U, 0 < w i) (A : ℝ → Finset ℕ)
    (hA : ∀ x ∈ Icc s (s+P), A x ⊆ U)
    (hf : IntervalIntegrable (fun x => value w b (A x) x) volume s (s+P))
    (mass : (∫ x in s..s+P, value w b (A x) x) ≤ P * exp (-B))
    {f : ℝ → ℝ} (fi : IntervalIntegrable f volume s (s+P))
    (hk : ∀ x ∈ Icc s (s+P), f x ≤ 0 ∨ f x + (A x).card * R ≤ T+1) :
    (∫ x in s..s+P, f x) ≤ P*exp (T-B) + poolTime w U P * (log 4 * exp (-R/2)) := by
  let L := fun (i : ℕ) (x : ℝ) => excess R (w i*x+b i)
  have li : ∀ i ∈ U, IntervalIntegrable (L i) volume s (s+P) :=
    fun i hi => excess_int (hw i hi) _ _ _ _
  have lis : IntervalIntegrable (fun x => ∑ i ∈ U, L i x) volume s (s+P) := by
    rw [show (fun x => ∑ i ∈ U, L i x) = ∑ i ∈ U, L i by ext x; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum U li
  have ae : ∀ᵐ x : ℝ, ∀ i ∈ U, 0 < sin (w i*x+b i)^2 :=
    (ae_ball_iff U.countable_toSet).mpr fun i hi => positive_ae (hw i hi) (b i)
  have est := intervalIntegral.integral_mono_ae_restrict (show s ≤ s+P by linarith)
    (fi.sub lis) (hf.const_mul (exp T)) (by
      filter_upwards [ae_restrict_of_ae ae, ae_restrict_mem measurableSet_Icc] with x hx hxs
      dsimp only [L]
      rcases hk x hxs with h|h
      · exact le_trans (sub_nonpos.mpr (h.trans (Finset.sum_nonneg fun _ _ => le_max_left _ _)))
          (mul_nonneg (exp_pos T).le (Finset.prod_nonneg fun _ _ => sq_nonneg _))
      refine le_trans ?_ (tangent w b (A x) T x (fun i hi => hx i (hA x hxs hi)))
      linarith [cap w b U (x := x) hR (A x) (hA x hxs) le_rfl])
  rw [intervalIntegral.integral_sub fi lis,
    intervalIntegral.integral_finsetSum li, intervalIntegral.integral_const_mul] at est
  have hi := est.trans (mul_le_mul_of_nonneg_left mass (exp_pos T).le)
  rw [mul_left_comm, ← Real.exp_add, ← sub_eq_add_neg] at hi
  apply (sub_le_iff_le_add.mp hi).trans
  apply add_le_add le_rfl
  rw [poolTime, Finset.sum_mul]
  exact Finset.sum_le_sum fun i h => window_tail hR (hw i h) _ _ _ hP

def low (A : ℝ → Finset ℕ) (D x : ℝ) : ℝ :=
  if ((A x).card : ℝ) ≤ D then 1 else 0

variable {s P B : ℝ} (hP : 0 < P) (hw : ∀ i ∈ U, 0 < w i) (A : ℝ → Finset ℕ)
    (hA : ∀ x ∈ Icc s (s+P), A x ⊆ U)
    (hf : IntervalIntegrable (fun x => value w b (A x) x) volume s (s+P))
    (mass : (∫ x in s..s+P, value w b (A x) x) ≤ P * exp (-B))
include hP hw hA hf mass

/-- Total participation in oscillator-time units, independent of the
number of changes in the roster. -/
theorem participation {R : ℝ} (hR : 0 ≤ R)
    (hi : IntervalIntegrable (fun x => ((A x).card : ℝ)) volume s (s+P)) :
    P*B ≤ R*(∫ x in s..s+P, ((A x).card : ℝ)) + poolTime w U P * (log 4 * exp (-R/2)) := by
  have e := deficit w b U (T := B) hP hR hw A hA hf mass
    ((intervalIntegrable_const (c := B+1)).sub (hi.const_mul R))
    (fun x _ => Or.inr (by linarith))
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hi.const_mul R),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    add_sub_cancel_left, sub_self, exp_zero] at e
  linarith

/-- Exponential bound on time spent at or below a given simultaneous count.
No independence, bound on switching speed, or bound on the peak is used. -/
theorem low_time {D : ℝ} (hd : 0 ≤ D) (hb : 0 ≤ B)
    (hi : IntervalIntegrable (low A D) volume s (s+P)) :
    (∫ x in s..s+P, low A D x) ≤ (P+poolTime w U P * log 4)*exp (-B/(2*D+1)) := by
  let t := B/(2*D+1)
  have ht : 0 ≤ t := by unfold t; positivity
  have et : (2*D+1)*t = B := mul_div_cancel₀ B (by positivity)
  have e := deficit w b U (T := 2*D*t) (R := 2*t) hP (by positivity) hw A hA hf mass hi
    (fun x _ => by
      unfold low
      split
      · next h => exact Or.inr (by nlinarith [mul_le_mul_of_nonneg_right h ht])
      · exact Or.inl le_rfl)
  rw [show 2*D*t-B = -t by linarith, show -(2*t)/2 = -t by ring] at e
  rw [neg_div, add_mul, mul_assoc (poolTime w U P)]
  exact e

/-- Stronger low-count bound when the pool is large. exp L is any upper
bound on the ratio of effective pool size to D. -/
theorem low_fraction {D L : ℝ} (hd : 0 < D)
    (hsize : poolTime w U P ≤ P*D*exp L)
    (hcost : D * log 4 ≤ B + L)
    (hi : IntervalIntegrable (low A D) volume s (s+P)) :
    (∫ x in s..s+P, low A D x) ≤
      P * exp ((D * (2*L + log 4) - B)/(2*D+1)) := by
  let t := (B+L-D*log 4)/(2*D+1)
  have ht : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have et : (2*D+1)*t = B+L-D*log 4 := mul_div_cancel₀ _ (by positivity)
  have hlog : 0 ≤ log 4 := log_nonneg (by norm_num)
  let c := 1 + D*log 4
  have hc : 0 < c := by unfold c; positivity
  have e := deficit w b U (T := 2*D*t+D*log 4) (R := 2*t) hP (by positivity)
    hw A hA hf mass (hi.const_mul c) (fun x _ => by
      dsimp only [low]
      split
      · next h => exact Or.inr (by dsimp [c]; nlinarith [mul_le_mul_of_nonneg_right h ht])
      · exact Or.inl (by simp))
  rw [intervalIntegral.integral_const_mul, show 2*D*t+D*log 4-B = L+ -t by linarith,
      show -(2*t)/2 = -t by ring, exp_add] at e
  have eq : (D*(2*L+log 4)-B)/(2*D+1) = L+ -t := by
    apply (div_eq_iff (by positivity : 2*D+1 ≠ 0)).mpr
    linarith
  rw [eq, exp_add]
  apply le_of_mul_le_mul_left _ hc
  refine e.trans ?_
  have hl := mul_le_mul_of_nonneg_right hsize (mul_nonneg hlog (exp_pos (-t)).le)
  unfold c
  linarith

end PrimeWindow
#print axioms PrimeWindow.compress
#print axioms PrimeWindow.off_peak
#print axioms PrimeWindow.full_int
#print axioms PrimeWindow.half_tail
#print axioms PrimeWindow.reflect_integral
#print axioms PrimeWindow.period_tail
#print axioms PrimeWindow.window_tail
#print axioms PrimeWindow.deficit
#print axioms PrimeWindow.participation
#print axioms PrimeWindow.low_time
#print axioms PrimeWindow.low_fraction
