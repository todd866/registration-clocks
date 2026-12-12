import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A scalar event law from pairwise inhibition

Time is in units of inverse pair strength. Each unordered active pair
silences one member at rate 2/N. Each active member reports at rate a/N.
The first report ends the interval. We work directly with the finite
forward equation in weak form. No limit theorem for Markov chains is used.
-/

noncomputable section
namespace Competition

/-- N is the original population. x = n/N and h = 1/N. -/
def gen (a h x : ℝ) (f : ℝ → ℝ) : ℝ :=
  x*(x-h)/h * (f (x-h) - f x) - a*x*f x

/-- Pair rates for within A, mixed and within B encounters.
A wins every mixed encounter. -/
def pair (h x : ℝ) := x*(x-h)/h
def mixed (h x y : ℝ) := 2*x*y/h

theorem lump (h x y : ℝ) :
    pair h x + mixed h x y + pair h y = pair h (x+y) := by
  unfold pair mixed
  rw [← add_div, ← add_div]
  ring

/-- Exact reduction of the two-type generator on total activity.
The signal ignores which type won, even though future composition changes. -/
theorem total_readout (a h x y : ℝ) (f : ℝ → ℝ) :
    pair h x * (f ((x-h)+y) - f (x+y)) +
    (mixed h x y + pair h y) * (f (x+(y-h)) - f (x+y)) -
    (a*x + a*y) * f (x+y) = gen a h (x+y) f := by
  unfold gen
  rw [show x-h+y=x+y-h by ring, show x+(y-h)=x+y-h by ring]
  change _ = pair h (x+y) * _ - _
  rw [← lump]
  ring

/-- If only A reports, B becomes invisible on functions of A alone. -/
theorem selected_readout (a h x y : ℝ) (f : ℝ → ℝ) :
    pair h x * (f (x-h) - f x) +
    (mixed h x y + pair h y) * (f x - f x) - a*x*f x = gen a h x f := by
  simp [gen, pair]

def curve (t : ℝ) : ℝ := (1+t)⁻¹
def tail (a t : ℝ) : ℝ := (1+t) ^ (-a)

theorem dcurve {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt curve (-(curve t)^2) t := by
  have h := (((hasDerivAt_id' t).const_add 1).inv (by linarith : 1+t ≠ 0))
  unfold curve
  change HasDerivAt (fun s : ℝ => (1+s)⁻¹) _ _
  simp [inv_pow, div_eq_mul_inv] at h ⊢
  exact h

theorem dtail (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (tail a) (-a * curve t * tail a t) t := by
  have hp : 0 < 1+t := by linarith
  have d := ((hasDerivAt_id' t).const_add 1).rpow_const (p := -a) (Or.inl hp.ne')
  rw [Real.rpow_sub_one hp.ne'] at d
  unfold tail curve
  convert d using 1
  ring

/-- The drift of squared deviation, before taking expectations. -/
theorem dissipation {a h x q : ℝ} (ha : 0 ≤ a) (hh : 0 < h)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hq : 0 ≤ q) :
    2*(x-q)*q^2 + gen a h x (fun z => (z-q)^2) ≤ 3*h := by
  have id : 2*(x-q)*q^2 + gen a h x (fun z => (z-q)^2) =
      -(2*(x+q)+a*x)*(x-q)^2 + h*(3*x^2-2*x*q-x*h) := by
    unfold gen
    field_simp
    ring
  rw [id]
  have hb : 3*x^2-2*x*q-x*h ≤ 3 := by
    nlinarith [mul_nonneg hx hq, mul_nonneg hx hh.le]
  nlinarith only [mul_le_mul_of_nonneg_left hb hh.le,
    mul_nonneg (show 0 ≤ 2*(x+q)+a*x by positivity) (sq_nonneg (x-q))]

/-- A mean value inequality on a closed interval, allowing length zero. -/
theorem integrate_bound {F : ℝ → ℝ} {t c : ℝ} (ht : 0 ≤ t) (hz : F 0 = 0)
    (H : ∀ u ∈ Set.Icc 0 t, ∃ v, HasDerivAt F v u ∧ v ≤ c) : F t ≤ c*t := by
  rcases ht.eq_or_lt with e|e
  · rw [← e, hz, mul_zero]
  choose d hd using fun u => show ∃ v, u ∈ Set.Icc 0 t → HasDerivAt F v u ∧ v ≤ c by
    by_cases h : u ∈ Set.Icc 0 t
    · obtain ⟨v,hv⟩ := H u h
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun hu => (h hu).elim⟩
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope F d e
    (fun z hz' => (hd z hz').1.continuousAt.continuousWithinAt)
    (fun z hz' => (hd z (Set.Ioo_subset_Icc_self hz')).1)
  rw [hz, sub_zero, sub_zero] at he
  exact (div_le_iff₀ e).mp (he ▸ (hd u (Set.Ioo_subset_Icc_self hu)).2)

variable {ι : Type} [Fintype ι]

/-- p t i is the joint mass at state i with no report by t.
The finite-state generator identity is the stochastic model assumption.
It permits any microstates projecting onto the same active fraction. -/
structure Law (ι : Type) [Fintype ι] (a h : ℝ) where
  x : ι → ℝ
  p : ℝ → ι → ℝ
  range : ∀ i, 0 ≤ x i ∧ x i ≤ 1
  pos : ∀ t, 0 ≤ t → ∀ i, 0 ≤ p t i
  sub : ∀ t, 0 ≤ t → ∑ i, p t i ≤ 1
  initial : ∀ f : ℝ → ℝ, (∑ i, p 0 i * f (x i)) = f 1
  weak : ∀ (t : ℝ), 0 ≤ t → ∀ (f : ℝ → ℝ → ℝ) (v : ℝ → ℝ),
    (∀ z, HasDerivAt (fun s => f s z) (v z) t) →
    HasDerivAt (fun s => ∑ i, p s i * f s (x i))
      (∑ i, p t i * (v (x i) + gen a h (x i) (f t))) t

variable {a h : ℝ} (P : Law ι a h)

def error (t : ℝ) := ∑ i, P.p t i * (P.x i - curve t)^2
def survivor (t : ℝ) := ∑ i, P.p t i

theorem concentrate (ha : 0 ≤ a) (hh : 0 < h) {t : ℝ} (ht : 0 ≤ t) :
    error P t ≤ 3*h*t := by
  apply integrate_bound ht
  · unfold error
    rw [P.initial (fun x => (x-curve 0)^2)]
    norm_num [curve]
  intro u hu
  have d := P.weak u hu.1 (fun s x => (x-curve s)^2) (fun x => 2*(x-curve u)*(curve u)^2)
    (fun z => by
      convert ((dcurve hu.1).const_sub z).pow 2 using 1
      push_cast
      ring)
  refine ⟨_,d,?_⟩
  calc
    _ ≤ ∑ i, P.p u i * (3*h) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (P.pos u hu.1 i)
      exact dissipation ha hh (P.range i).1 (P.range i).2
        (by have := hu.1; unfold curve; positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (by positivity) (P.sub u hu.1)

/-- A report removes mass in proportion to the remaining active fraction. -/
theorem report_flux {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (survivor P) (∑ i, P.p t i * (-a * P.x i)) t := by
  have d := P.weak t ht (fun _ _ => 1) (fun _ => 0) (fun _ => hasDerivAt_const _ _)
  simp only [gen, sub_self, mul_zero, mul_one, zero_sub, zero_add, neg_mul] at d ⊢
  exact d

/-- Young's inequality in a form adapted to the moving reference curve. -/
theorem flux_bound {t : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (d x : ℝ) :
    2*d*(-a*x + a*curve t) ≤
      2*a*curve t*d^2 + a*(1+t)*(x-curve t)^2 := by
  have hq : 0 < curve t := by unfold curve; positivity
  have H := mul_nonneg (show 0 ≤ a * curve t by positivity)
    (sq_nonneg (d + (1+t)*(x-curve t)))
  have he : a*curve t*(d + (1+t)*(x-curve t))^2 =
      a*curve t*d^2 + 2*a*d*(x-curve t) + a*(1+t)*(x-curve t)^2 := by
    unfold curve
    have : 0 < 1+t := by linarith
    field_simp
    ring
  rw [he] at H
  linarith only [H, mul_nonneg (mul_nonneg ha hq.le) (sq_nonneg d)]

theorem averaged_flux {t : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (d : ℝ) :
    2*d*((∑ i, P.p t i * (-a * P.x i)) + a*curve t*survivor P t) ≤
      2*a*curve t*d^2 + a*(1+t)*error P t := by
  have hc : 0 < curve t := by unfold curve; positivity
  calc
    _ = ∑ i, P.p t i * (2*d*(-a*P.x i + a*curve t)) := by
        unfold survivor
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ ≤ ∑ i, P.p t i * (2*a*curve t*d^2 + a*(1+t)*(P.x i-curve t)^2) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (flux_bound ht ha d (P.x i)) (P.pos t ht i)
    _ = (∑ i, P.p t i) * (2*a*curve t*d^2) + a*(1+t)*error P t := by
        unfold error
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ ≤ _ := add_le_add (mul_le_of_le_one_left (by positivity) (P.sub t ht)) le_rfl

/-- Finite-horizon convergence of the first report law. The right hand
side goes to zero with h = 1/N at each fixed time. -/
theorem waiting_law (ha : 0 ≤ a) (hh : 0 < h) {t : ℝ} (ht : 0 ≤ t) :
    (survivor P t - tail a t)^2 ≤ a*(1+t)*(3*h*t)*t := by
  change (fun s => (survivor P s - tail a s)^2) t ≤ _
  apply integrate_bound ht
  · have h0 : survivor P 0 = 1 := by
      simpa [survivor] using P.initial (fun _ => 1)
    simp [tail,h0]
  intro u hu
  let d := survivor P u - tail a u
  have H := ((report_flux P hu.1).sub (dtail a hu.1)).pow 2
  refine ⟨_,H,?_⟩
  have hf := averaged_flux P hu.1 ha d
  have hv := hu.1
  have he : error P u ≤ 3*h*t :=
    (concentrate P ha hh hu.1).trans (mul_le_mul_of_nonneg_left hu.2 (by positivity))
  have h0 : 0 ≤ error P u := Finset.sum_nonneg fun i _ =>
    mul_nonneg (P.pos u hv i) (sq_nonneg _)
  have hm : a*(1+u)*error P u ≤ a*(1+t)*(3*h*t) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hu.2]) ha) he h0 (by positivity)
  dsimp [d] at hf
  norm_num at hf ⊢
  linarith only [hf,hm]

/-- Reparameterising the selected channel by its own initial population
fraction f rescales both its internal step size and time. -/
theorem rescale {r h : ℝ} (hr : 0 < r) (hh : 0 < h) (a z : ℝ) (f : ℝ → ℝ) :
    gen a h (r*z) (fun y => f (y/r)) = r * gen a (h/r) z f := by
  dsimp [gen]
  rw [show (r*z-h)/r=z-h/r by field_simp, show r*z/r=z by field_simp]
  field_simp

theorem selected_separates {a t u v : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hu : 0 ≤ u) (huv : u < v) : tail a (v*t) < tail a (u*t) := by
  unfold tail
  exact (Real.rpow_lt_rpow_iff_of_neg (by nlinarith) (by positivity)
    (neg_neg_of_pos ha)).mpr (by nlinarith)

/-- Expected first report time starting with k+1 active units,
with all rates divided by the original population N. -/
def mean (a N : ℝ) : ℕ → ℝ
  | 0 => N/a
  | k+1 => N / (((k:ℝ)+2)*(k+1+a)) + (k+1)/(k+1+a) * mean a N k

/-- Probability of reaching the last active unit without reporting. -/
def last (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => ((k:ℝ)+1)/(k+1+a) * last a k

theorem finite_mean {a : ℝ} (ha : 0 < a) (N : ℝ) (k : ℕ) :
    (a-1)*mean a N k = N/((k:ℝ)+1) - N/a * last a k := by
  induction k with
  | zero =>
    simp [mean,last]
    field_simp
  | succ k ih =>
    rw [mean,last,mul_add, ← mul_assoc, mul_comm (a-1) (((k:ℝ)+1)/(k+1+a)),
      mul_assoc, ih]
    push_cast
    field_simp
    ring

def harmonic : ℕ → ℝ
  | 0 => 1
  | k+1 => harmonic k + 1/((k:ℝ)+2)

theorem critical_mean (N : ℝ) (k : ℕ) :
    mean 1 N k = N/((k:ℝ)+1) * harmonic k := by
  induction k with
  | zero => simp [mean,harmonic]
  | succ k ih =>
    rw [mean,ih,harmonic]
    push_cast
    field_simp
    ring

/-- A single active unit eventually reports. Any finite population has
a finite mean bounded by the mean of that slowest exponential. -/
theorem mean_bound {a N : ℝ} (ha : 0 < a) (hn : 0 < N) (k : ℕ) :
    0 < mean a N k ∧ mean a N k ≤ N/a := by
  induction k with
  | zero => rw [mean]; exact ⟨by positivity,le_rfl⟩
  | succ k ih =>
    rw [mean]
    have H := ih.1
    constructor
    · positivity
    · apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih.2 (by positivity)))
      field_simp
      nlinarith [show 0 < N*a by positivity, show 0 ≤ N*a*(k:ℝ) by positivity]

/-- Fraction of A among the initially prepared population, still active
at release, in the deterministic limit. -/
def active (f t : ℝ) := f / (1+f*t)

/-- A delayed selective probe reads the fraction still active. -/
theorem delayed_ratio {a t u f : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hf : 0 ≤ f) :
    tail a (f*(t+u)) / tail a (f*t) = tail a (active f t * u) := by
  unfold tail active
  rw [← Real.div_rpow (by positivity) (by positivity)]
  congr 1
  have : 0 < 1+f*t := by positivity
  field_simp
  ring

/-- Elapsed time hides the starting fraction progressively, with an
explicit attenuation factor. -/
theorem contrast {t f g : ℝ} (ht : 0 ≤ t) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    active g t - active f t = (g-f)/((1+g*t)*(1+f*t)) := by
  unfold active
  have : 0 < 1+g*t := by positivity
  have : 0 < 1+f*t := by positivity
  field_simp
  ring

theorem delayed_separates {a t u f g : ℝ}
    (ha : 0 < a) (ht : 0 ≤ t) (hu : 0 < u) (hf : 0 ≤ f) (hfg : f < g) :
    tail a (active g t * u) < tail a (active f t * u) := by
  have hg := hf.trans hfg.le
  apply selected_separates ha hu (by unfold active; positivity)
  rw [← sub_pos, contrast ht hf hg]
  exact div_pos (sub_pos.mpr hfg) (by positivity)

/-- Pathwise error when replacing selected survival through release
and through the endpoint by deterministic approximations b and c.
X = pre-release total survival, Y = pre-release selected survival,
Z = full-interval selected survival, W = post-release selected survival.
All four here are probabilities conditional on a competition path. -/
theorem switch_error {X Y Z W b c : ℝ} (hx : 0 ≤ X) (hx1 : X ≤ 1)
    (hw : 0 ≤ W) (hw1 : W ≤ 1) (hz : Z = Y*W) :
    |b*(X*W) - c*X| ≤ |Y-b| + |Z-c| := by
  have e : b*(X*W)-c*X = X*((b-Y)*W+(Z-c)) := by rw [hz]; ring
  rw [e,abs_mul,abs_of_nonneg hx]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) hx1)
  apply le_trans (abs_add_le _ _)
  rw [abs_mul, abs_of_nonneg hw, abs_sub_comm b Y]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hw1) le_rfl

/-- First and second moments control fluctuations of the conditional
survival. Apply with rates a and 2a. -/
theorem double_rate {a t : ℝ} (ht : 0 ≤ t) :
    tail (2*a) t = (tail a t)^2 := by
  unfold tail
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num
  ring_nf

/-- The finite system already distinguishes different prefix sizes by
the initial slope of the waiting-time survival. -/
theorem initial_slope (r : ℝ) :
    HasDerivAt (fun t => survivor P (r*t)) (-a*r) 0 := by
  have d := report_flux P (le_refl 0)
  rw [P.initial (fun x => -a*x), mul_one] at d
  have ds : HasDerivAt (survivor P) (-a) (r*0) := by simpa using d
  have d0 := ds.comp 0 ((hasDerivAt_id' (0:ℝ)).const_mul r)
  simp only [mul_one] at d0
  exact d0

theorem finite_identification {κ : Type} [Fintype κ] {a h h' : ℝ}
    (P : Law ι a h) (Q : Law κ a h') (ha : 0 < a) (r s : ℝ)
    (heq : ∀ t : ℝ, 0 ≤ t → survivor P (r*t) = survivor Q (s*t)) : r = s := by
  have d : HasDerivWithinAt (fun t => survivor Q (s*t)) (-a*r) (Set.Ici 0) 0 :=
    (initial_slope P r).hasDerivWithinAt.congr
      (fun t ht => (heq t ht).symm) (heq 0 le_rfl).symm
  exact mul_left_cancel₀ (neg_ne_zero.mpr ha.ne')
    ((d.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      ((initial_slope Q s).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)))

/-! ### A ladder of rank thresholds

For any number of pairs of ranks, encode one bit by putting a third
or two thirds of the pair's mass into its stronger rank. A probe ends
at the first rank in a chosen pair, so earlier pairs contribute only
their common total mass. A countable ideal family can use geometric
pair weights. No infinite-population stochastic process is postulated. -/

def cut (offset weight : ℝ) (b : Bool) :=
  offset + (if b then 2 else 1) * weight / 3

def profile {I : Type} (offset weight : I → ℝ) (a t u : ℝ) (bits : I → Bool) (i : I) :=
  tail a (active (cut (offset i) (weight i) (bits i)) t * u)

theorem independent_probes {I : Type} (offset weight : I → ℝ)
    (ho : ∀ i, 0 ≤ offset i) (hw : ∀ i, 0 < weight i)
    {a t u : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hu : 0 < u) :
    Function.Injective (profile offset weight a t u) := by
  intro b c eq
  funext i
  have h := congrFun eq i
  dsimp [profile] at h
  have sep := delayed_separates ha ht hu
    (show 0 ≤ cut (offset i) (weight i) false by
      simp [cut]; linarith [ho i, hw i])
    (show cut (offset i) (weight i) false < cut (offset i) (weight i) true by
      simp [cut]; linarith [hw i])
  cases e : b i <;> cases e' : c i <;> try rfl
  · rw [e,e'] at h
    exact (sep.ne h.symm).elim
  · rw [e,e'] at h
    exact (sep.ne h).elim

def weight (i : ℕ) : ℝ := (1/2 : ℝ)^(i+1)
def offset (i : ℕ) : ℝ := 1-(1/2 : ℝ)^i

theorem consecutive (i : ℕ) : offset (i+1) = offset i + weight i := by
  unfold offset weight
  rw [pow_succ]
  ring

theorem countable_profile {a t u : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hu : 0 < u) :
    Function.Injective (profile offset weight a t u) := by
  apply independent_probes offset weight _ _ ha ht hu
  · intro i
    exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  · intro i
    unfold weight
    positivity

/-- The same geometry that allows infinitely many ideal probes
limits the separation available at a fixed measurement precision. -/
theorem tail_lipschitz {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hxy : x < y) :
    tail a x - tail a y ≤ a*(y-x) := by
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope (tail a)
    (fun t => -a*curve t*tail a t) hxy
    (fun t ht => (dtail a (hx.trans ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => dtail a (hx.trans ht.1.le))
  have h0 := hx.trans hz.1.le
  have hc : curve z ≤ 1 := by
    unfold curve
    rw [inv_eq_one_div]
    exact (div_le_one (by linarith : 0 < 1+z)).mpr (by linarith)
  have htail : tail a z ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith) (by linarith)
  have h1 : a * curve z * tail a z ≤ a :=
    (mul_le_of_le_one_right (by unfold curve; positivity) htail).trans
      (mul_le_of_le_one_right ha.le hc)
  have h2 : -a ≤ (tail a y - tail a x)/(y-x) := by rw [← e]; linarith
  linarith [ (le_div_iff₀ (sub_pos.mpr hxy)).mp h2 ]

theorem resolution {a t u f g : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hu : 0 < u)
    (hf : 0 ≤ f) (hfg : f < g) :
    tail a (active f t * u) - tail a (active g t * u) ≤
    a * ((g-f)/((1+g*t)*(1+f*t)) * u) := by
  have hg := hf.trans hfg.le
  have hs : active f t < active g t := by
    rw [← sub_pos,contrast ht hf hg]
    exact div_pos (sub_pos.mpr hfg) (by positivity)
  rw [← contrast ht hf hg,sub_mul]
  exact tail_lipschitz ha (by unfold active; positivity) (mul_lt_mul_of_pos_right hs hu)

/-- The midpoint is compatible with both predictions at this tolerance. -/
theorem overlap {a t u f g e : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hu : 0 < u)
    (hf : 0 ≤ f) (hfg : f < g) (he : a*((g-f)/((1+g*t)*(1+f*t))*u) ≤ 2*e) :
    ∃ r, |tail a (active f t*u) - r| ≤ e ∧ |tail a (active g t*u) - r| ≤ e := by
  have h := (resolution ha ht hu hf hfg).trans he
  have s := delayed_separates ha ht hu hf hfg
  refine ⟨(tail a (active f t*u) + tail a (active g t*u))/2, ?_, ?_⟩ <;>
    rw [abs_le] <;> constructor <;> linarith

/-- Vary pair strength c at fixed per-component report strength b.
Physical time t corresponds to c*t in normalised units. -/
def physical (b c t : ℝ) := tail (b/c) (c*t)

theorem initial_hazard {c : ℝ} (hc : 0 < c) (b : ℝ) :
    HasDerivAt (physical b c) (-b) 0 := by
  have d := dtail (b/c) (show 0 ≤ c*0 by simp)
  have H := d.comp 0 ((hasDerivAt_id' (0:ℝ)).const_mul c)
  simp [tail,curve] at H
  have he : -(b/c*c) = -b := by field_simp
  rw [he] at H
  exact H

theorem inverse_hazard {c b t : ℝ} (hc : 0 < c) (hb : 0 < b) (ht : 0 ≤ t) :
    HasDerivAt (physical b c) (-(physical b c t) / (1/b + c/b*t)) t := by
  have d := dtail (b/c) (mul_nonneg hc.le ht)
  have H := d.comp t ((hasDerivAt_id' t).const_mul c)
  have hp : 0 < 1+c*t := by positivity
  convert H using 1
  · rfl
  · unfold physical curve
    field_simp

/-- The response displacement from changing only bit i. -/
def displacement {I : Type} [DecidableEq I] (o w : I → ℝ) (a t u : ℝ) (i j : I) :=
  profile o w a t u (fun k => decide (k = i)) j -
    profile o w a t u (fun _ => false) j

/-- Linear independence, stated as the finite-relation criterion.
This is about the space of conditional response probabilities, without
a claim about the dimension of an arbitrary nonlinear realisation. -/
theorem independent_directions {I : Type} [DecidableEq I] (o w : I → ℝ)
    (ho : ∀ i, 0 ≤ o i) (hw : ∀ i, 0 < w i)
    {a t u : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hu : 0 < u)
    (s : Finset I) (c : I → ℝ)
    (h : ∀ j, ∑ i ∈ s, c i * displacement o w a t u i j = 0) :
    ∀ j ∈ s, c j = 0 := by
  intro j hj
  have hjj : displacement o w a t u j j ≠ 0 := by
    have sep := delayed_separates ha ht hu
      (show 0 ≤ cut (o j) (w j) false by simp [cut]; linarith [ho j,hw j])
      (show cut (o j) (w j) false < cut (o j) (w j) true by simp [cut]; linarith [hw j])
    simpa [displacement,profile] using sub_ne_zero.mpr sep.ne
  specialize h j
  rw [Finset.sum_eq_single_of_mem j hj] at h
  · exact (mul_eq_zero.mp h).resolve_right hjj
  · intro i _ hi
    simp [displacement, profile, Ne.symm hi]

theorem countable_directions {a t u : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hu : 0 < u)
    (s : Finset ℕ) (c : ℕ → ℝ)
    (h : ∀ j, ∑ i ∈ s, c i * displacement offset weight a t u i j = 0) :
    ∀ j ∈ s, c j = 0 := by
  apply independent_directions offset weight _ _ ha ht hu s c h
  · intro i
    exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  · intro i
    unfold weight
    positivity

/-- A diagonal response with nonzero entries cannot factor through fewer
linear channels. This also applies to Jacobians of smooth local models,
provided the whole preparation dependence factors through that state. -/
theorem channel_bound {d m : ℕ}
    (A : Matrix (Fin d) (Fin m) ℝ) (B : Matrix (Fin m) (Fin d) ℝ)
    (v : Fin d → ℝ) (hv : ∀ i, v i ≠ 0)
    (hf : A * B = Matrix.diagonal v) : d ≤ m := by
  classical
  have h := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)
  rw [hf, Matrix.rank_diagonal] at h
  simpa [hv] using h

/-- The derivative in the admitted fraction never vanishes at finite
age with a positive reporting strength and nonzero probe duration. -/
theorem sensitivity {a t u f : ℝ} (ht : 0 ≤ t) (hu : 0 < u)
    (hf : 0 ≤ f) (ha : 0 < a) :
    ∃ v : ℝ, v < 0 ∧ HasDerivAt (fun g => tail a (active g t * u)) v f := by
  have hp : 0 < 1+f*t := by positivity
  have da : HasDerivAt (fun g => active g t) (1/(1+f*t)^2) f := by
    have h := (hasDerivAt_id' f).div (((hasDerivAt_id' f).mul_const t).const_add 1) hp.ne'
    rw [show (1*(1+f*t)-f*(1*t))/(1+f*t)^2 = 1/(1+f*t)^2 by ring] at h
    exact h
  have hu' : 0 ≤ active f t * u := by unfold active; positivity
  have der := (dtail a hu').comp f (da.mul_const u)
  refine ⟨_,?_,der⟩
  have pq : 0 < curve (active f t * u) := by unfold curve; positivity
  have ps : 0 < tail a (active f t * u) := by unfold tail; positivity
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) pq) ps)
    (by positivity)

/-- Local dimension bound for d independently adjustable prefix fractions.
The two matrices may be the Jacobians of decoder and encoder. -/
theorem smooth_channels {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin d) ℝ) (f v : Fin d → ℝ)
    {a t u : ℝ} (ht : 0 ≤ t) (hu : 0 < u) (ha : 0 < a) (hf : ∀ i, 0 ≤ f i)
    (hd : ∀ i, HasDerivAt (fun g => tail a (active g t * u)) (v i) (f i))
    (he : A * B = Matrix.diagonal v) : d ≤ m := by
  apply channel_bound A B v _ he
  intro i
  obtain ⟨w,hw,dh⟩ := sensitivity ht hu (hf i) ha
  rw [(hd i).unique dh]
  exact hw.ne

#print axioms lump
#print axioms total_readout
#print axioms selected_readout
#print axioms dcurve
#print axioms dtail
#print axioms dissipation
#print axioms integrate_bound
#print axioms concentrate
#print axioms report_flux
#print axioms flux_bound
#print axioms averaged_flux
#print axioms waiting_law
#print axioms rescale
#print axioms selected_separates
#print axioms finite_mean
#print axioms critical_mean
#print axioms mean_bound
#print axioms delayed_ratio
#print axioms contrast
#print axioms delayed_separates
#print axioms switch_error
#print axioms double_rate
#print axioms initial_slope
#print axioms finite_identification
#print axioms independent_probes
#print axioms consecutive
#print axioms countable_profile
#print axioms tail_lipschitz
#print axioms resolution
#print axioms overlap
#print axioms initial_hazard
#print axioms inverse_hazard
#print axioms independent_directions
#print axioms countable_directions
#print axioms channel_bound
#print axioms sensitivity
#print axioms smooth_channels
end Competition
