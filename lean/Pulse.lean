import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A scalar clock with a reversible readout gate. Times are lags on a reference
record. This is a conditional response across preparations, not a claim
that a single sampled interval determines the state of its generator.
-/
noncomputable section
namespace Grigolini2026.Pulse
open Finset
open scoped BigOperators
abbrev Scales := Finset ℝ

def Positive (A : Scales) : Prop := ∀ a ∈ A, 0 < a

def response (A : Scales) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ a ∈ A, w a / (t + a)

def hazard (A : Scales) (w : ℝ → ℝ) (base gate t : ℝ) : ℝ :=
  base / (t + 1) + gate * response A w t

def cost (A : Scales) (w : ℝ → ℝ) (base gate t : ℝ) : ℝ :=
  base * Real.log (t + 1) + gate * ∑ a ∈ A, w a * (Real.log (t + a) - Real.log a)

/-- The hazard is the derivative of the negative log survivor. -/
theorem cost_deriv (A : Scales) (w : ℝ → ℝ) (base gate : ℝ)
    (hA : Positive A) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (cost A w base gate) (hazard A w base gate t) t := by
  have d (a : ℝ) (ha : 0 < a) :
      HasDerivAt (fun s : ℝ => Real.log (s+a)) (1/(t+a)) t :=
    ((hasDerivAt_id' t).add_const a).log (by dsimp; linarith)
  have term (a : ℝ) (ha : a ∈ A) :
      HasDerivAt (fun s : ℝ => w a * (Real.log (s+a) - Real.log a)) (w a/(t+a)) t := by
    simpa only [mul_one_div] using ((d a (hA a ha)).sub_const (Real.log a)).const_mul (w a)
  have ds := HasDerivAt.fun_sum (u := A) term
  change HasDerivAt (fun s => base * Real.log (s+1) + gate * ∑ a ∈ A, w a * (Real.log (s+a) - Real.log a)) _ t
  simpa only [hazard, response, Pi.add_def, mul_one_div] using
    ((d 1 (by norm_num)).const_mul base).add (ds.const_mul gate)

/-- Eliminate one scale and one lag from a vanishing response. -/
private theorem pivot {t s a b : ℝ} (ht : 0 < t) (hs : 0 < s) (hb : 0 < b) (w : ℝ) :
    (t+a) * (w / (t+b)) - (s+a) * (w / (s+b)) =
      (t-s) * ((w * (b-a) / (s+b)) / (t+b)) := by
  have nt : t+b ≠ 0 := by linarith
  have ns : s+b ≠ 0 := by linarith
  field_simp
  ring

/-- Cauchy interpolation at arbitrary distinct positive lags, via elimination.
The weights can have either sign. The set of candidate scales is known. -/
theorem scalar_separates (A T : Scales) (w : ℝ → ℝ)
    (hA : Positive A) (hT : Positive T) (hc : A.card ≤ T.card)
    (hz : ∀ t ∈ T, response A w t = 0) : ∀ a ∈ A, w a = 0 := by
  classical
  induction A using Finset.induction_on generalizing T w with
  | empty => simp
  | @insert a A ha ih =>
    obtain ⟨s, hs⟩ := Finset.card_pos.mp
      (lt_of_lt_of_le (Finset.card_pos.mpr ⟨a, mem_insert_self a A⟩) hc)
    have hA' : Positive A := fun b hb => hA b (mem_insert_of_mem hb)
    let v := fun b => w b * (b-a) / (s+b)
    have hz' : ∀ t ∈ T.erase s, response A v t = 0 := by
      intro t ht
      obtain ⟨hne, ht'⟩ := mem_erase.mp ht
      have e : (t+a) * response (insert a A) w t - (s+a) * response (insert a A) w s =
          (t-s) * response (insert a A) v t := by
        unfold response
        rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
        exact sum_congr rfl fun b hb => pivot (hT t ht') (hT s hs) (hA b hb) (w b)
      rw [hz t ht', hz s hs] at e
      have ev := (mul_eq_zero.mp (show (t-s) * response (insert a A) v t = 0 by
        rw [← e]; ring)).resolve_left (sub_ne_zero.mpr hne)
      simpa [response, sum_insert ha, v] using ev
    have c' : A.card ≤ (T.erase s).card := by
      rw [card_insert_of_notMem ha] at hc
      rw [card_erase_of_mem hs]
      omega
    have small := ih (T.erase s) v hA' (fun t ht => hT t (mem_erase.mp ht).2) c' hz'
    have remw : ∀ b ∈ A, w b = 0 := by
      intro b hb
      have hsb : s + b ≠ 0 := (add_pos (hT s hs) (hA' b hb)).ne'
      have hba : b ≠ a := by rintro rfl; contradiction
      have h := small b hb
      unfold v at h
      exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hsb)).resolve_right
        (sub_ne_zero.mpr hba)
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · have h := hz s hs
      unfold response at h
      rw [sum_insert ha, sum_eq_zero (fun j hj => by rw [remw j hj, zero_div]), add_zero] at h
      exact (div_eq_zero_iff.mp h).resolve_right (add_pos (hT s hs) (hA b (mem_insert_self b A))).ne'
    · exact remw b hb

theorem locked (A : Scales) (w v : ℝ → ℝ) (base : ℝ) :
    hazard A w base 0 = hazard A v base 0 ∧ cost A w base 0 = cost A v base 0 := by
  constructor <;> funext t <;> simp [hazard, cost]

/-- A single common release test distinguishes every different weight vector
on this known support, using at most as many lags as scales. -/
theorem release (A T : Scales) (w v : ℝ → ℝ) (base gate : ℝ)
    (hA : Positive A) (hT : Positive T) (hc : A.card ≤ T.card) (hg : gate ≠ 0)
    (he : ∀ t ∈ T, hazard A w base gate t = hazard A v base gate t) :
    ∀ a ∈ A, w a = v a := by
  have zero : ∀ t ∈ T, response A (fun a => w a - v a) t = 0 := by
    intro t ht
    have e := mul_left_cancel₀ hg (add_left_cancel (he t ht))
    simp only [response, sub_div, sum_sub_distrib]
    exact sub_eq_zero.mpr e
  exact fun a ha => sub_eq_zero.mp (scalar_separates A T _ hA hT hc zero a ha)

/-- If a controller can supply every release response, it separates all
preparations which differ on even one active scale. -/
theorem memory {X Z : Type} (A T : Scales) (w : X → ℝ → ℝ) (base gate : ℝ)
    (hA : Positive A) (hT : Positive T) (hc : A.card ≤ T.card) (hg : gate ≠ 0)
    (sep : ∀ x y, (∀ a ∈ A, w x a = w y a) → x = y)
    (encode : X → Z) (decode : Z → ℝ → ℝ)
    (fits : ∀ x, ∀ t ∈ T, decode (encode x) t = hazard A (w x) base gate t) :
    Function.Injective encode := by
  intro x y h
  apply sep x y
  apply release A T _ _ base gate hA hT hc hg
  intro t ht
  rw [← fits x t ht, ← fits y t ht, h]

open Filter Topology

/-- The long-lag slope discards the allocation over scales. -/
theorem slope (A : Scales) (w : ℝ → ℝ) (base gate : ℝ) :
    Tendsto (fun t => t * hazard A w base gate t) atTop
      (𝓝 (base + gate * ∑ a ∈ A, w a)) := by
  have term (a c : ℝ) :
      Tendsto (fun t : ℝ => t * (c / (t + a))) atTop (𝓝 c) := by
    have h : Tendsto (fun t : ℝ => t + a) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    have h' := (tendsto_const_nhds (x := c)).sub (h.inv_tendsto_atTop.const_mul (a*c))
    rw [mul_zero, sub_zero] at h'
    refine h'.congr' ?_
    filter_upwards [h.eventually (eventually_gt_atTop 0)] with t ht
    have nt : t + a ≠ 0 := ne_of_gt ht
    change c - a*c * (t+a)⁻¹ = t * (c / (t+a))
    field_simp
    ring
  have ds := tendsto_finsetSum A (fun a _ => term a (w a))
  refine ((term 1 base).add (ds.const_mul gate)).congr' ?_
  filter_upwards with t
  simp only [hazard, response, ← mul_sum]
  ring

/-- Power transform of an alignment threshold. A radial CDF
q^k and success probability q^m give exponent k/m. -/
theorem registration_cdf {r k m : ℝ} (hr : 0 < r) :
    (r ^ (1 / m)) ^ k = r ^ (k / m) := by
  rw [← Real.rpow_mul hr.le, one_div, div_eq_mul_inv, mul_comm]

/-- As the number of independent coordinates grows, all mass leaves any
fixed inner ball of fractional radius r < 1. -/
theorem shell {r : ℝ} (hr : 0 ≤ r) (hlt : r < 1) :
    Tendsto (fun k : ℕ => r ^ k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one hr hlt

/-- The pre level is a common convex interpolation of during and post
for every channel that sees the same affine gate. -/
theorem affine_pre (a w gd gp ga u : ℝ) (h : gp = (1-u)*gd + u*ga) :
    a + gp*w = (1-u)*(a+gd*w) + u*(a+ga*w) := by
  rw [h]
  ring

/-- A uniform error budget on three points bounds interpolation error. -/
theorem rounding {x y z X Y Z ε u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (hx : |x-X| ≤ ε) (hy : |y-Y| ≤ ε) (hz : |z-Z| ≤ ε)
    (h : X = (1-u)*Y + u*Z) :
    |(x-y) - u*(z-y)| ≤ 2*ε := by
  rw [abs_le] at hx hy hz ⊢
  have hn : 0 ≤ 1-u := by linarith
  constructor
  · linarith [mul_le_mul_of_nonneg_left hy.2 hn, mul_le_mul_of_nonneg_left hz.2 hu]
  · linarith [mul_le_mul_of_nonneg_left hy.1 hn, mul_le_mul_of_nonneg_left hz.1 hu]

/-- A, C are rebounds and B, D are drops. Eliminate the common fraction. -/
theorem obstruction {A B C D ε u : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C)
    (h1 : |B-u*A| ≤ 2*ε) (h2 : |D-u*C| ≤ 2*ε) :
    |C*B-A*D| ≤ 2*ε*(A+C) := by
  rw [abs_le] at h1 h2 ⊢
  constructor
  · linarith [mul_le_mul_of_nonneg_left h1.1 hc, mul_le_mul_of_nonneg_left h2.2 ha]
  · linarith [mul_le_mul_of_nonneg_left h1.2 hc, mul_le_mul_of_nonneg_left h2.1 ha]

/-- Sharp for positive rebounds with the sum of drops between zero and
the sum of rebounds. The two residuals then have opposite signs. -/
theorem balance {A B C D : ℝ} (h : 0 < A+C) :
    B-(B+D)/(A+C)*A = (C*B-A*D)/(A+C) ∧
    D-(B+D)/(A+C)*C = -(C*B-A*D)/(A+C) := by
  constructor <;> field_simp <;> ring

/-- Move the central point and both endpoints by half the residual. -/
theorem attain {x y z u r : ℝ} (h : r = (x-y)-u*(z-y)) :
    x-r/2 = (1-u)*(y+r/2) + u*(z+r/2) := by
  rw [h]
  ring

/-- Increasing radial dimension and alignment depth together can leave
every conditional success probability identical, quantile by quantile. -/
theorem hidden_scaling {u k m c : ℝ} (hu : 0 < u) (hk : 0 < k) (hc : 0 < c) :
    (u ^ (1 / (c*k))) ^ (c*m) = (u ^ (1/k)) ^ m := by
  rw [← Real.rpow_mul hu.le, ← Real.rpow_mul hu.le]
  congr 1
  field_simp

/-- A concrete four-scale redistribution. Same total, log-scale moment and
initial hazard. The scale grid is 16^j for j = -2,-1,0,1. -/
theorem redistribution :
    (-1:ℝ)+18-33+16 = 0 ∧
    (-1:ℝ)*(-2)+18*(-1)-33*0+16*1 = 0 ∧
    (-1:ℝ)*256+18*16-33+16/16 = 0 := by norm_num

/-- For the same redistribution, the difference in hazards changes sign
exactly once at positive lag, at 17/16. The common positive factor is omitted. -/
theorem crossing {t : ℝ} (ht : 0 < t) :
    -1/(t+1/256) + 18/(t+1/16) - 33/(t+1) + 16/(t+16) =
      (15^2 * 255 / 256) * t * (17/16 - t) /
        ((t+1/256)*(t+1/16)*(t+1)*(t+16)) := by
  have h1 : t+1/256 ≠ 0 := by linarith
  have h2 : t+1/16 ≠ 0 := by linarith
  have h3 : t+1 ≠ 0 := by linarith
  have h4 : t+16 ≠ 0 := by linarith
  field_simp
  ring

/-! A minimal reversible update, indexed by actual registrations. The two
orientations can stand for two groups of relative phases. This is a chosen
dynamical hypothesis. General release and memory do not require this update. -/

def carry : ℕ → Bool → Bool
  | 0, x => x
  | n+1, x => !(carry n x)

theorem two_ticks (n : ℕ) (x : Bool) : carry (n+2) x = carry n x := by
  simp [carry]

theorem opposite (n : ℕ) : carry n false = !(carry n true) := by
  induction n with
  | zero => rfl
  | succ n h => simp [carry, h]

/-- A fresh fair draw at release and a retained, initially balanced pair
are identical for every pooled scalar statistic, at each fixed count. -/
theorem pooled (n : ℕ) (f : Bool → ℝ) :
    (f (carry n false) + f (carry n true)) / 2 = (f false + f true) / 2 := by
  rw [opposite]
  cases carry n true <;> simp [add_comm]

/-- A retained contrast changes sign at the next registration. -/
theorem reversal (n : ℕ) (f : Bool → ℝ) :
    f (carry (n+1) false) - f (carry (n+1) true) =
      -(f (carry n false) - f (carry n true)) := by
  rw [carry, carry, opposite]
  cases carry n true <;> simp

/-- Move one unit of registration weight away from the reference scale
1 to a slower scale a. Every such change preserves the tail exponent. -/
def contrast (a : Set.Ioi (1:ℝ)) (t : Set.Ioi (0:ℝ)) : ℝ :=
  1 / (t.val + a.val) - 1 / (t.val + 1)

/-- Infinite linear dimension in a scalar lag curve, at fixed tail slope.
This concerns a family of conditional responses. It is not a lower bound
on nonlinear state dimension inferred from a single observed trace. -/
theorem infinite_contrasts : LinearIndependent ℝ contrast := by
  classical
  rw [linearIndependent_iff']
  intro s g h
  let A := s.image (fun a => a.val)
  let w := fun a : ℝ => if ha : 1 < a then g ⟨a, ha⟩ * (1-a) else 0
  have hp : Positive A := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := mem_image.mp ha
    exact lt_trans zero_lt_one b.property
  have hz : ∀ t ∈ A, response A w t = 0 := by
    intro t ht
    let u : Set.Ioi (0:ℝ) := ⟨t, hp t ht⟩
    have hu := congrFun h u
    rw [Finset.sum_apply, Pi.zero_apply] at hu
    calc
      response A w t = (t+1) * ∑ a ∈ s, (g a • contrast a) u := by
        unfold response A
        rw [sum_image (fun a _ b _ he => Subtype.ext he), mul_sum]
        refine sum_congr rfl ?_
        intro a _
        have ha : 1 < a.val := a.property
        have ht' := hp t ht
        have hn : t + a.val ≠ 0 := by linarith
        have ht1 : t + 1 ≠ 0 := by linarith
        simp only [w, dite_eq_left ha, Pi.smul_apply, smul_eq_mul, contrast, u]
        field_simp
        ring
      _ = 0 := by rw [hu, mul_zero]
  intro a ha
  have hh := scalar_separates A A w hp hp le_rfl hz a.val (mem_image_of_mem _ ha)
  have h1 : 1 < a.val := a.property
  simp only [w, dite_eq_left h1] at hh
  exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr (ne_of_lt h1))

/-- Even the locked, single-parameter waiting law has infinite linear
delay rank. The private weights are completely invisible here. -/
theorem locked_lags (A : Scales) (w : ℝ → ℝ) {base : ℝ} (hb : 0 < base) :
    LinearIndependent ℝ (fun a : Set.Ioi (1:ℝ) => fun t : Set.Ioi (0:ℝ) =>
      hazard A w base 0 (t.val + (a.val - 1))) := by
  classical
  rw [linearIndependent_iff']
  intro s g h
  let B := s.image (fun a => a.val)
  let v := fun a : ℝ => if ha : 1 < a then g ⟨a, ha⟩ * base else 0
  have hp : Positive B := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := mem_image.mp ha
    exact lt_trans zero_lt_one b.property
  have hz : ∀ t ∈ B, response B v t = 0 := by
    intro t ht
    have hu := congrFun h (⟨t, hp t ht⟩ : Set.Ioi (0:ℝ))
    rw [Finset.sum_apply, Pi.zero_apply] at hu
    unfold response B
    rw [sum_image (fun a _ b _ he => Subtype.ext he), ← hu]
    refine sum_congr rfl ?_
    intro a _
    have ha : 1 < a.val := a.property
    simp only [v, dite_eq_left ha, Pi.smul_apply, smul_eq_mul, hazard, zero_mul, add_zero,
      show t + (a.val - 1) + 1 = t + a.val by ring, mul_div_assoc]
  intro a ha
  have hh := scalar_separates B B v hp hp le_rfl hz a.val (mem_image_of_mem _ ha)
  have h1 : 1 < a.val := a.property
  simp only [v, dite_eq_left h1] at hh
  exact (mul_eq_zero.mp hh).resolve_right hb.ne'

/-- Counting one event at most once per bin, a write at e can only affect
external starts s with s < e ≤ s + width. A pathwise bound, independent
of renewal, binning probabilities and independence assumptions. -/
theorem window_coverage (E S : Finset ℕ) (width : ℕ)
    (live : ∀ s ∈ S, ∃ e ∈ E, s < e ∧ e ≤ s + width) :
    S.card ≤ E.card * width := by
  let P := E ×ˢ Finset.range width
  let f := fun q : ℕ × ℕ => q.1 - (q.2 + 1)
  have sub : S ⊆ P.image f := by
    intro s hs
    obtain ⟨e, he, hse, hes⟩ := live s hs
    apply mem_image.mpr
    refine ⟨(e, e-s-1), mem_product.mpr ⟨he, mem_range.mpr (by omega)⟩, ?_⟩
    change e - (e - s - 1 + 1) = s
    omega
  exact le_trans (card_le_card sub) (le_trans card_image_le (by simp [P]))

#print axioms window_coverage
#print axioms locked_lags
#print axioms infinite_contrasts
#print axioms two_ticks
#print axioms opposite
#print axioms pooled
#print axioms reversal
#print axioms hidden_scaling
#print axioms redistribution
#print axioms crossing
#print axioms affine_pre
#print axioms rounding
#print axioms obstruction
#print axioms balance
#print axioms attain
#print axioms shell
#print axioms registration_cdf
#print axioms memory
#print axioms slope
#print axioms cost_deriv
#print axioms scalar_separates
#print axioms locked
#print axioms release
end Grigolini2026.Pulse
