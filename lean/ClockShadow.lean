module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A corner in a two-channel record and its removal by one delay

The state space may be infinite dimensional. The extremum on each
fibre is an actual maximum, not a limiting supremum. The delayed
readout uses a specified shear, not a generic embedding assumption.
-/
public noncomputable section
namespace ClockShadow
open scoped RealInnerProductSpace ContDiff
open Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def total (u v : E) : ℝ := ‖u‖^2 + ‖v‖^2
def imbalance (u v : E) : ℝ := ‖u‖^2 - ‖v‖^2
def cross (u v : E) : ℝ := 2 * ⟪u, v⟫
def radius (x y : ℝ) := Real.sqrt (x^2 + y^2)
def peak (C : ℝ) (p : E × E) := C - total p.1 p.2
def readout (p : E × E) := (imbalance p.1 p.2, cross p.1 p.2)
def shadow (C : ℝ) (p : ℝ × ℝ) := C - radius p.1 p.2

theorem smooth_peak (C : ℝ) : ContDiff ℝ ∞ (peak (E := E) C) :=
  contDiff_const.sub ((contDiff_fst.norm_sq ℝ).add (contDiff_snd.norm_sq ℝ))

theorem smooth_readout : ContDiff ℝ ∞ (readout (E := E)) :=
  ((contDiff_fst.norm_sq ℝ).sub (contDiff_snd.norm_sq ℝ)).prodMk
    (contDiff_const.mul (contDiff_fst.inner ℝ contDiff_snd))

theorem gram_identity (u v : E) :
    (total u v)^2 - (radius (imbalance u v) (cross u v))^2 =
      4 * (‖u‖^2 * ‖v‖^2 - ⟪u, v⟫^2) := by
  unfold radius
  rw [Real.sq_sqrt (by positivity)]
  unfold total imbalance cross
  ring

theorem lower_bound (u v : E) : radius (imbalance u v) (cross u v) ≤ total u v := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) 2
  rw [sq_abs, mul_pow] at h
  have hp : 0 ≤ total u v := by unfold total; positivity
  nlinarith [gram_identity u v]

/-- Any planar reading is obtained by two multiples of one unit vector. -/
theorem planar_lift (x y : ℝ) :
    ∃ a b : ℝ, a^2 - b^2 = x ∧ 2*a*b = y ∧ a^2+b^2 = radius x y := by
  let r := radius x y
  have h : r^2 = x^2 + y^2 := Real.sq_sqrt (by positivity)
  have hx : |x| ≤ r := by
    unfold r radius
    exact Real.le_sqrt (abs_nonneg _) (by positivity) |>.mpr (by rw [sq_abs]; nlinarith)
  let a := Real.sqrt ((r+x)/2)
  let b := Real.sqrt ((r-x)/2)
  have ha : a^2 = (r+x)/2 := Real.sq_sqrt (by linarith [(abs_le.mp hx).1])
  have hb : b^2 = (r-x)/2 := Real.sq_sqrt (by linarith [(abs_le.mp hx).2])
  have hc : 2*a*b = |y| := by
    have hj : (2*a*b)^2 = y^2 := by rw [mul_pow,mul_pow,ha,hb]; nlinarith
    rw [← Real.sqrt_sq_eq_abs,← hj,Real.sqrt_sq (by unfold a b; positivity)]
  rcases le_total 0 y with hy | hy
  · exact ⟨a,b,by linarith, hc.trans (abs_of_nonneg hy),by change a^2+b^2=r; linarith⟩
  · refine ⟨a,-b,?_,?_,?_⟩
    · rw [neg_sq]; linarith
    · rw [mul_neg,hc,abs_of_nonpos hy,neg_neg]
    · rw [neg_sq]; change a^2+b^2=r; linarith

theorem fibre_maximum (e : E) (he : ‖e‖ = 1) (C x y : ℝ) :
    IsGreatest {z : ℝ | ∃ p : E × E, readout p = (x,y) ∧ peak C p = z}
      (shadow C (x,y)) := by
  constructor
  · obtain ⟨a,b,hx,hy,hr⟩ := planar_lift x y
    refine ⟨(a • e,b • e),?_,?_⟩
    · simp only [readout,imbalance,cross,norm_smul,he,mul_one,Real.norm_eq_abs,sq_abs,
        real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,one_pow,hx]
      rw [← hy]; congr 1; ring
    · simp [peak,shadow,total,norm_smul,he,sq_abs,hr]
  · rintro _ ⟨⟨u,v⟩,hp,rfl⟩
    rw [← hp]
    exact sub_le_sub_left (lower_bound u v) C

theorem corner (C : ℝ) : ¬ DifferentiableAt ℝ (shadow C) (0,0) := by
  intro h
  have hd : DifferentiableAt ℝ (fun t : ℝ => (t,(0:ℝ))) 0 :=
    differentiableAt_id.prodMk (differentiableAt_const 0)
  have hl := h.comp (f := fun t : ℝ => (t,(0:ℝ))) (0:ℝ) hd
  have eq : (fun t : ℝ => C - (shadow C ∘ (fun s : ℝ => (s,(0:ℝ)))) t) = abs := by
    funext t
    simp [shadow,radius,Real.sqrt_sq_eq_abs]
  apply not_differentiableAt_abs_zero
  rw [← eq]
  exact (differentiableAt_const C).sub hl

/-- Both coordinates are smooth along any smooth history, even at
an instant where the extremum over compatible states has a corner. -/
theorem smooth_history (C : ℝ) (p : ℝ → E × E) (h : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (peak C ∘ p) ∧ ContDiff ℝ ∞ (readout ∘ p) :=
  ⟨(smooth_peak C).comp h, smooth_readout.comp h⟩


/-- The second vector is fixed while it drives the first one. -/
def shear (t : ℝ) (p : E × E) := (p.1 + t • p.2, p.2)

theorem shear_add (s t : ℝ) (p : E × E) :
    shear s (shear t p) = shear (t+s) p := by simp [shear,add_smul,add_assoc]

theorem delayed_cross (t : ℝ) (u v : E) :
    cross (u + t • v) v = cross u v + 2*t*‖v‖^2 := by
  rw [cross,cross,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  ring

def recover (t x y later : ℝ) := x + (later - y)/t

theorem one_delay (t : ℝ) (ht : t ≠ 0) (u v : E) :
    recover t (imbalance u v) (cross u v) (cross (u+t • v) v) = total u v := by
  rw [recover,delayed_cross,imbalance,total]
  field_simp
  ring

theorem smooth_recovery (t C : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => C - recover t p.1 p.2.1 p.2.2) := by
  unfold recover
  fun_prop

/-- The extra reading breaks an exact collision of the first two.
The all-zero state has total 0 and the orthogonal pair has total 2. -/
theorem collision (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪u,v⟫ = 0) :
    readout (u,v) = readout ((0:E), (0:E)) ∧ total u v = 2 ∧ total (0:E) 0 = 0 := by
  norm_num [readout,imbalance,cross,total,hu,hv,ho]

theorem error_bound {t ε dx dy dz : ℝ} (ht : 0 < t)
    (hx : |dx| ≤ ε) (hy : |dy| ≤ ε) (hz : |dz| ≤ ε) (x y z : ℝ) :
    |recover t (x+dx) (y+dy) (z+dz) - recover t x y z| ≤ ε + 2*ε/t := by
  rw [show recover t (x+dx) (y+dy) (z+dz) - recover t x y z = dx + (dz-dy)/t by
    unfold recover; ring]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos ht]
  exact add_le_add hx (div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith)) ht.le)

/-- On the same state space a smooth two-coordinate record retains
the peak exactly. Dimension alone cannot force a corner. -/
theorem regular_control (C : ℝ) :
    ContDiff ℝ ∞ (fun p : E × E => (‖p.1‖^2, ‖p.2‖^2)) ∧
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => C - (p.1+p.2)) ∧
    ∀ u v : E, peak C (u,v) = C - (‖u‖^2+‖v‖^2) :=
  ⟨(contDiff_fst.norm_sq ℝ).prodMk (contDiff_snd.norm_sq ℝ),
    contDiff_const.sub (contDiff_fst.add contDiff_snd),fun _ _ => rfl⟩


/-- Weighted independent fair signs. The accumulator starts at zero.
This binary recursion averages every sign string with equal mass. -/
def average (f : ℝ → ℝ) : List ℝ → ℝ → ℝ
  | [], x => f x
  | w :: ws, x => (average f ws (x+w) + average f ws (x-w))/2

def weightMass (ws : List ℝ) := (ws.map (fun w => w^2)).sum

theorem second_moment (ws : List ℝ) (x : ℝ) :
    average (fun y => y^2) ws x = x^2 + weightMass ws := by
  induction ws generalizing x with
  | nil => simp [average,weightMass]
  | cons w ws ih =>
    rw [average,ih,ih]
    simp [weightMass]
    ring

theorem concentration (ws : List ℝ) (δ : ℝ) (hδ : 0 < δ) :
    average (fun y => if δ ≤ |y| then 1 else 0) ws 0 ≤ weightMass ws / δ^2 := by
  have aux : ∀ (v : List ℝ) (x : ℝ),
      average (fun y => if δ ≤ |y| then 1 else 0) v x * δ^2 ≤
        average (fun y => y^2) v x := by
    intro v
    induction v with
    | nil =>
      intro x
      simp only [average]
      split
      · rw [one_mul,← sq_abs x]
        exact pow_le_pow_left₀ hδ.le (by assumption) 2
      · rw [zero_mul]; exact sq_nonneg _
    | cons w v ih =>
      intro x
      simp only [average]
      linarith [ih (x+w),ih (x-w)]
  apply (le_div_iff₀ (by positivity : 0 < δ^2)).mpr
  simpa only [second_moment,zero_pow (by decide : 2 ≠ 0),zero_add] using aux ws 0

theorem equal_weights (n : ℕ) (hn : 0 < n) :
    weightMass (List.replicate n (1 / (n:ℝ))) = 1 / (n:ℝ) := by
  simp [weightMass,List.sum_replicate,nsmul_eq_mul]
  field_simp

/-- At unit total and zero imbalance the error of using the extremal
value is 1-|y|. This expectation bound needs no asymptotic assumptions. -/
theorem mean_error (ws : List ℝ) (b : ℝ) (hb : 0 < b) (hv : weightMass ws ≤ b^2) :
    1-b ≤ average (fun y => 1-|y|) ws 0 := by
  have aux : ∀ (v : List ℝ) (x : ℝ),
      2*b*(1-average (fun y => 1-|y|) v x) ≤ average (fun y => y^2) v x + b^2 := by
    intro v
    induction v with
    | nil =>
      intro x
      rw [average,average]
      have h := sq_nonneg (|x|-b)
      rw [sub_sq,sq_abs] at h
      linarith
    | cons w v ih =>
      intro x
      simp only [average]
      linarith [ih (x+w),ih (x-w)]
  have h := aux ws 0
  rw [second_moment,zero_pow (by decide : 2 ≠ 0),zero_add] at h
  apply le_of_mul_le_mul_left _ hb
  linarith

/-- One timing calibration. C = -a₀ and a = a₀ + total. The upper
envelope in log survival has the same sharp corner at any T > 0. -/
def survival (C T s : ℝ) := Real.exp ((C-s)*Real.log (1+T))

theorem log_survival (C T s : ℝ) :
    Real.log (survival C T s) = (C-s)*Real.log (1+T) := by
  rw [survival,Real.log_exp]

theorem survival_order {C T r s : ℝ} (h : 0 < T) :
    survival C T r ≤ survival C T s ↔ s ≤ r := by
  unfold survival
  rw [Real.exp_le_exp,mul_le_mul_iff_left₀ (Real.log_pos (by linarith : 1 < 1+T))]
  exact sub_le_sub_iff_left C

theorem delay_survival (C T t : ℝ) (ht : t ≠ 0) (u v : E) :
    survival C T (recover t (imbalance u v) (cross u v) (cross (u+t • v) v)) =
      survival C T (total u v) := by rw [one_delay t ht]

/-- The shadow can develop a kink *in time* even as both recorded
channels and the true value follow polynomials on the same run. -/
theorem crossing (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪u,v⟫ = 0)
    (t : ℝ) : readout (shear t (u,v)) = (t^2,2*t) ∧ total (u+t • v) v = 2+t^2 := by
  simp only [shear,readout,imbalance,total,norm_add_sq_real,real_inner_smul_right,
    norm_smul,hu,hv,ho,Real.norm_eq_abs,mul_one,sq_abs,cross,inner_add_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq]
  constructor
  · congr 1 <;> ring
  · ring

theorem time_profile (t : ℝ) : radius (t^2) (2*t) = |t| * Real.sqrt (t^2+4) := by
  unfold radius
  rw [show (t^2)^2 + (2*t)^2 = t^2*(t^2+4) by ring,
    Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq_eq_abs]

theorem time_corner (C : ℝ) :
    ¬ DifferentiableAt ℝ (fun t : ℝ => shadow C (t^2,2*t)) 0 := by
  intro h
  have hs : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (t^2+4)) 0 :=
    ((differentiableAt_id.pow 2).add (differentiableAt_const 4)).sqrt (by norm_num)
  have he : (fun t : ℝ => (C - shadow C (t^2,2*t)) / Real.sqrt (t^2+4)) = abs := by
    funext t
    simp only [shadow,time_profile,sub_sub_cancel]
    exact mul_div_cancel_right₀ _ (by positivity)
  apply not_differentiableAt_abs_zero
  rw [← he]
  exact ((differentiableAt_const C).sub h).div hs (by norm_num)

theorem shear_corner (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪u,v⟫ = 0)
    (C : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ => peak C (shear t (u,v))) ∧
    ¬ DifferentiableAt ℝ (fun t : ℝ => shadow C (readout (shear t (u,v)))) 0 := by
  constructor
  · apply (smooth_peak C).comp
    unfold shear
    fun_prop
  · simp_rw [fun t => (crossing u v hu hv ho t).1]
    exact time_corner C


/-- A single scalar channel. Three samples of imbalance suffice. -/
def traceAt (u v : E) (s : ℝ) := imbalance (u+s • v) v

theorem trace_polynomial (u v : E) (s : ℝ) :
    traceAt u v s = imbalance u v + s * cross u v + s^2 * ‖v‖^2 := by
  rw [traceAt,imbalance,imbalance,cross,norm_add_sq_real,real_inner_smul_right,norm_smul,
      mul_pow,Real.norm_eq_abs,sq_abs]
  ring

def fromTrace (h x₀ x₁ x₂ : ℝ) := x₀ + (x₂-2*x₁+x₀)/h^2

theorem three_samples (u v : E) {h : ℝ} (hh : h ≠ 0) :
    fromTrace h (traceAt u v 0) (traceAt u v h) (traceAt u v (2*h)) = total u v := by
  simp only [fromTrace,trace_polynomial,imbalance,total]
  field_simp
  ring

/-- For every lag, two samples admit a collision of size 2. -/
theorem two_insufficient (e f : E) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (ho : ⟪e,f⟫ = 0)
    (h : ℝ) : ∃ u v p q : E,
      traceAt u v 0 = traceAt p q 0 ∧ traceAt u v h = traceAt p q h ∧
      total u v = total p q + 2 := by
  have hfo : ⟪f,e⟫ = 0 := (real_inner_comm e f).trans ho
  refine ⟨(-h/2) • e + f,e,(h/2) • e,0,?_⟩
  simp only [trace_polynomial,imbalance,total,cross,norm_add_sq_real,inner_add_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq,hfo,ho,he,hf,
    inner_zero_right,norm_zero,norm_smul,Real.norm_eq_abs,mul_one,sq_abs]
  constructor
  · ring
  · constructor <;> ring

theorem trace_error {h ε d₀ d₁ d₂ : ℝ} (hh : h ≠ 0)
    (h₀ : |d₀| ≤ ε) (h₁ : |d₁| ≤ ε) (h₂ : |d₂| ≤ ε) (x₀ x₁ x₂ : ℝ) :
    |fromTrace h (x₀+d₀) (x₁+d₁) (x₂+d₂) - fromTrace h x₀ x₁ x₂| ≤
      ε + 4*ε/h^2 := by
  rw [show fromTrace h (x₀+d₀) (x₁+d₁) (x₂+d₂) - fromTrace h x₀ x₁ x₂ =
      d₀ + (d₂-2*d₁+d₀)/h^2 by unfold fromTrace; ring]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (sq_pos_of_ne_zero hh)]
  apply add_le_add h₀
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [abs_le] at *
  constructor <;> linarith

/-- A full trajectory still cannot certify ambient dimension. Realise
the pair by (a,0) and (b,d) in a Euclidean plane. This realises every
later imbalance, cross reading and total, with the same shear law. -/
theorem planar_history (u v : E) :
    ∃ a b d : ℝ, ∀ t : ℝ,
      traceAt u v t = (a+t*b)^2+(t*d)^2-(b^2+d^2) ∧
      cross (u+t • v) v = 2*((a+t*b)*b+t*d*d) ∧
      total (u+t • v) v = (a+t*b)^2+(t*d)^2+(b^2+d^2) := by
  have lift : ∃ a b d : ℝ, a^2 = ‖u‖^2 ∧ a*b = ⟪u,v⟫ ∧ b^2+d^2 = ‖v‖^2 := by
    by_cases h : u = 0
    · exact ⟨0,0,‖v‖,by simp [h],by simp [h],by simp⟩
    let b := ⟪u,v⟫ / ‖u‖
    have ha := norm_pos_iff.mpr h
    have hb : ‖u‖ * b = ⟪u,v⟫ := by unfold b; field_simp
    have hv : 0 ≤ ‖v‖^2 - b^2 := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) 2
      rw [sq_abs,← hb,mul_pow,mul_pow] at hp
      exact sub_nonneg.mpr (le_of_mul_le_mul_left hp (pow_pos ha 2))
    exact ⟨‖u‖,b,Real.sqrt (‖v‖^2-b^2),rfl,hb,by rw [Real.sq_sqrt hv]; ring⟩
  obtain ⟨a,b,d,ha,hb,hd⟩ := lift
  refine ⟨a,b,d,fun t => ?_⟩
  have q : total (u+t • v) v = traceAt u v t + 2*‖v‖^2 := by
    unfold total traceAt imbalance
    ring
  rw [q,trace_polynomial,delayed_cross,imbalance,cross,← ha,← hb,← hd]
  exact ⟨by ring,by ring,by ring⟩

/-- If channel-selective survival can be measured in separate matched
preparations, its normalised log contrast supplies the scalar trace. -/
def timingContrast (C H : ℝ) (u v : E) (s : ℝ) :=
  (Real.log (survival C H (‖v‖^2)) -
   Real.log (survival C H (‖u+s • v‖^2))) / Real.log (1+H)

theorem log_contrast (u v : E) (C H s : ℝ) (hH : 0 < H) :
    timingContrast C H u v s = traceAt u v s := by
  have hp := Real.log_pos (by linarith : 1 < 1+H)
  unfold timingContrast survival traceAt imbalance
  rw [Real.log_exp,Real.log_exp,div_eq_iff hp.ne']
  ring

theorem predict_pooled (u v : E) (C H h : ℝ) (hH : 0 < H) (hh : h ≠ 0) :
    survival C H (fromTrace h (timingContrast C H u v 0)
      (timingContrast C H u v h) (timingContrast C H u v (2*h))) =
    survival C H (total u v) := by
  simp only [log_contrast u v C H _ hH, three_samples u v hh]

/-- Independent prediction for a held-out fourth measurement. -/
theorem fourth_sample (u v : E) (h : ℝ) :
    traceAt u v (3*h) = 3*traceAt u v (2*h) - 3*traceAt u v h + traceAt u v 0 := by
  simp only [trace_polynomial]
  ring

theorem fourth_residual (u v : E) (h : ℝ) {ε d₀ d₁ d₂ d₃ : ℝ}
    (h₀ : |d₀| ≤ ε) (h₁ : |d₁| ≤ ε) (h₂ : |d₂| ≤ ε) (h₃ : |d₃| ≤ ε) :
    |(traceAt u v (3*h)+d₃) - (3*(traceAt u v (2*h)+d₂)
      - 3*(traceAt u v h+d₁) + (traceAt u v 0+d₀))| ≤ 8*ε := by
  rw [fourth_sample]
  rw [abs_le] at *
  constructor <;> linarith

#print axioms smooth_peak
#print axioms smooth_readout
#print axioms gram_identity
#print axioms lower_bound
#print axioms planar_lift
#print axioms fibre_maximum
#print axioms corner
#print axioms smooth_history
#print axioms shear_add
#print axioms delayed_cross
#print axioms one_delay
#print axioms smooth_recovery
#print axioms collision
#print axioms error_bound
#print axioms regular_control
#print axioms second_moment
#print axioms concentration
#print axioms equal_weights
#print axioms mean_error
#print axioms log_survival
#print axioms survival_order
#print axioms delay_survival
#print axioms crossing
#print axioms time_profile
#print axioms time_corner
#print axioms shear_corner
#print axioms trace_polynomial
#print axioms three_samples
#print axioms two_insufficient
#print axioms trace_error
#print axioms planar_history
#print axioms log_contrast
#print axioms predict_pooled
#print axioms fourth_sample
#print axioms fourth_residual
end ClockShadow
