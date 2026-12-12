import ClockSlice
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

noncomputable section
open Real Set ClockSlice
namespace ClockBalance

/-- Density on the graph of a clock. U is the spatial flux of one scalar law. -/
def density (ρ : ℝ × Space → ℝ) (U : ℝ × Space → Space) (τ : ℝ → Space → ℝ)
    (s : ℝ) (x : Space) : ℝ :=
  ρ (τ s x,x) - ∑ i : Fin 3, slope (τ s) x i * U (τ s x,x) i

/-- The mixed derivative condition is explicit. q is the instantaneous clock rate. -/
theorem transport (ρ : ℝ × Space → ℝ) (U : ℝ × Space → Space) (τ : ℝ → Space → ℝ)
    (s : ℝ) (x : Space) (q : Space → ℝ) (d : ℝ)
    (hr : HasDerivAt (fun t => ρ (t,x)) d (τ s x))
    (hu : DifferentiableAt ℝ U (τ s x,x)) (ht : DifferentiableAt ℝ (τ s) x)
    (hq : DifferentiableAt ℝ q x) (hs : HasDerivAt (fun z => τ z x) (q x) s)
    (mix : ∀ i, HasDerivAt (fun z => slope (τ z) x i) (slope q x i) s) :
    deriv (fun z => density ρ U τ z x) s + divAt (scaled U (τ s) q) x =
      q x * (d + divAt (fun y => U (τ s x,y)) x) := by
  have htime : HasDerivAt (fun t => U (t,x)) (accel U (τ s x) x) (τ s x) :=
    (hu.comp (f := fun t => (t,x)) (τ s x) (differentiableAt_id.prodMk
      (differentiableAt_const x))).hasDerivAt
  have hf (i : Fin 3) : HasDerivAt (fun z => U (τ z x,x) i) (q x * accel U (τ s x) x i) s := by
    have c := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (htime.scomp s hs)
    exact c
  have h := (hr.comp s hs).fun_sub (HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (mix i).fun_mul (hf i)))
  unfold density
  simp only [Function.comp_def] at h
  rw [h.deriv, scaled_divergence U (τ s) q x hu ht hq, divergence U (τ s) x hu ht,
    Finset.sum_add_distrib]
  have eq : (∑ i, slope (τ s) x i * (q x * accel U (τ s x) x i)) =
      q x * ∑ i, slope (τ s) x i * accel U (τ s x) x i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [eq]
  ring

/-- The net source is preserved up to multiplication by the clock rate. -/
theorem residual_iff (r q : ℝ) (hq : 0 < q) : q*r = 0 ↔ r = 0 := by
  simp [hq.ne']

/-- The clock seen along a material path also includes its spatial displacement. -/
theorem material (v u q g : ℝ) (h : 0 < 1-g*u) :
    v = (q+g*v)*u ↔ v = q*u/(1-g*u) := by
  rw [eq_div_iff h.ne']
  constructor <;> intro e <;> linarith

/-- If measured speed relative to a stagnation point is at most L*r,
the material density is at most M and the source component is at least c/r,
then the clock rate is bounded by a constant times r². -/
theorem rate_cap (v u q m r L M c : ℝ) (hr : 0 < r) (hc : 0 < c) (hq : 0 ≤ q)
    (hm : 0 < m) (hM : m ≤ M) (hu : c ≤ u*r) (hv : v ≤ L*r)
    (hL : 0 ≤ L) (flux : m*v = q*u) : q ≤ (M*L/c)*r^2 := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  calc
    q*c ≤ q*(u*r) := by gcongr
    _ = m*v*r := by rw [← mul_assoc, ← flux]
    _ ≤ M*(L*r)*r := by
      have e := (mul_le_mul_of_nonneg_left hv hm.le).trans
        (mul_le_mul_of_nonneg_right hM (mul_nonneg hL hr.le))
      exact mul_le_mul_of_nonneg_right e hr.le
    _ = _ := by ring

/-- Bounded logarithmic clock speed prevents reaching the endpoint. Only
continuity is required at the endpoint itself. -/
theorem gap_bound (t : ℝ → ℝ) (T S K : ℝ) (hS : 0 ≤ S)
    (hc : ContinuousOn t (Icc 0 S))
    (h : ∀ s ∈ Ioo 0 S, ∃ q, HasDerivAt t q s ∧ q ≤ K*(T-t s)) :
    T-t 0 ≤ exp (K*S)*(T-t S) := by
  let f := fun s => exp (K*s)*(T-t s)
  have df (s : ℝ) (hs : s ∈ interior (Icc 0 S)) :
      DifferentiableAt ℝ f s ∧ 0 ≤ deriv f s := by
    rw [interior_Icc] at hs
    obtain ⟨q,hq,hk⟩ := h s hs
    have d := (((hasDerivAt_id' s).const_mul K).exp).fun_mul (hq.const_sub T)
    refine ⟨d.differentiableAt, ?_⟩
    unfold f
    rw [d.deriv]
    linarith [mul_le_mul_of_nonneg_left hk (exp_pos (K*s)).le]
  have cont : ContinuousOn f (Icc 0 S) :=
    (show Continuous (fun s : ℝ => exp (K*s)) by fun_prop).continuousOn.mul
      (continuousOn_const.sub hc)
  have mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 S) cont
    (fun s hs => (df s hs).1.differentiableWithinAt) (fun s hs => (df s hs).2)
  simpa [f] using mono (left_mem_Icc.mpr hS) (right_mem_Icc.mpr hS) hS

/-- Conditional obstruction for a fixed probe. -/
theorem no_endpoint (t : ℝ → ℝ) (T S L M c : ℝ) (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hc : 0 < c) (h0 : t 0 < T) (hcont : ContinuousOn t (Icc 0 S))
    (data : ∀ s ∈ Ioo 0 S, ∃ v u q m r : ℝ, HasDerivAt t q s ∧ 0 ≤ q ∧
      0 < r ∧ r^2 = T-t s ∧ 0 < m ∧ m ≤ M ∧ c ≤ u*r ∧ v ≤ L*r ∧ m*v = q*u) :
    t S < T := by
  have b := gap_bound t T S (M*L/c) hS hcont (by
    intro s hs
    obtain ⟨v,u,q,m,r,d,hq,hr,e,hm,hM,hu,hv,flux⟩ := data s hs
    exact ⟨q,d,e ▸ rate_cap v u q m r L M c hr hc hq hm hM hu hv hL flux⟩)
  exact sub_pos.mp (pos_of_mul_pos_right (lt_of_lt_of_le (sub_pos.mpr h0) b) (exp_pos _).le)


/-- On a material path the total derivative of sampled time is q/m. No
uniform upper density bound is needed for this form. -/
theorem path_no_endpoint (t : ℝ → ℝ) (T S L c : ℝ) (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hc : 0 < c) (h0 : t 0 < T) (hcont : ContinuousOn t (Icc 0 S))
    (data : ∀ s ∈ Ioo 0 S, ∃ v u q m r : ℝ, HasDerivAt t (q/m) s ∧ 0 ≤ q ∧
      0 < r ∧ r^2 = T-t s ∧ 0 < m ∧ c ≤ u*r ∧ v ≤ L*r ∧ m*v = q*u) :
    t S < T := by
  apply no_endpoint t T S L 1 c hS hL hc h0 hcont
  intro s hs
  obtain ⟨v,u,q,m,r,d,hq,hr,e,hm,hu,hv,flux⟩ := data s hs
  refine ⟨v,u,q/m,1,r,d,div_nonneg hq hm.le,hr,e,one_pos,le_rfl,hu,hv,?_⟩
  rw [one_mul,div_mul_eq_mul_div,eq_div_iff hm.ne',mul_comm v,flux]

/-- A finite endpoint with bounded recorded speed in the scalar scaling
model. This is a counterexample to replacing L*r by a constant. -/
def fast (s : ℝ) := 1-(1-s)^2

theorem bounded_speed (s : ℝ) (hs : s ∈ Ioo 0 1) :
    fast 0 = 0 ∧ fast 1 = 1 ∧
    ∃ r q u : ℝ, 0 < r ∧ r^2 = 1-fast s ∧ HasDerivAt fast q s ∧
      0 < q ∧ u*r = 1 ∧ q*u = 2 := by
  have h : 0 < 1-s := sub_pos.mpr hs.2
  refine ⟨by norm_num [fast], by norm_num [fast], 1-s,2*(1-s),1/(1-s),h,
    by simp [fast],?_,by positivity,div_mul_cancel₀ 1 h.ne',?_⟩
  · have d := ((((hasDerivAt_id' s).const_sub 1).pow 2).const_sub 1)
    convert d using 1
    · rfl
    norm_num
  · field_simp

theorem critical_tilt (r a w : ℝ) (hr : 0 < r) :
    1-(a*r)*(w/r) = 1-a*w := by field_simp


/-- On any one interval with a fixed logarithmic gap drop, a rate cap
imposes a minimum duration. No control outside this interval is needed. -/
theorem visit_length (t : ℝ → ℝ) (a b T K δ : ℝ) (hab : a ≤ b)
    (hc : Continuous t) (hb : t b < T)
    (drop : exp δ*(T-t b) ≤ T-t a)
    (cap : ∀ s ∈ Ioo a b, ∃ q, HasDerivAt t q s ∧ q ≤ K*(T-t s)) :
    δ ≤ K*(b-a) := by
  have h := gap_bound (fun z => t (a+z)) T (b-a) K (by linarith)
    (hc.comp (continuous_const.add continuous_id')).continuousOn (by
      intro z hz
      obtain ⟨q,d,e⟩ := cap (a+z) ⟨by linarith [hz.1],by linarith [hz.2]⟩
      refine ⟨q,?_,e⟩
      simpa only [Function.comp_def,mul_one] using d.comp z ((hasDerivAt_id' z).const_add a))
  rw [add_zero,add_sub_cancel] at h
  exact exp_le_exp.mp (le_of_mul_le_mul_right (drop.trans h) (sub_pos.mpr hb))

/-- Repeated disjoint log-scale windows suffice, even with arbitrary gaps. -/
theorem recurring (a b : ℕ → ℝ) (δ K : ℝ) (hp : 0 < δ) (hk : 0 < K)
    (sep : ∀ n, b n ≤ a (n+1)) (len : ∀ n, δ ≤ K*(b n-a n)) (S : ℝ) :
    ∃ n, S < b n := by
  have h (n : ℕ) : ((n:ℝ)+1)*δ ≤ K*(b n-a 0) := by
    induction n with
    | zero => simpa using len 0
    | succ n ih =>
      push_cast
      linarith [len (n+1),mul_le_mul_of_nonneg_left (sep n) hk.le]
  obtain ⟨n,hn⟩ := exists_nat_gt (K*(S-a 0)/δ)
  refine ⟨n,?_⟩
  apply lt_of_mul_lt_mul_left _ hk.le
  linarith [h n,(div_lt_iff₀ hp).mp hn]
end ClockBalance
#print axioms ClockBalance.transport
#print axioms ClockBalance.residual_iff
#print axioms ClockBalance.material
#print axioms ClockBalance.rate_cap
#print axioms ClockBalance.gap_bound
#print axioms ClockBalance.no_endpoint
#print axioms ClockBalance.path_no_endpoint
#print axioms ClockBalance.bounded_speed
#print axioms ClockBalance.critical_tilt
#print axioms ClockBalance.visit_length
#print axioms ClockBalance.recurring
