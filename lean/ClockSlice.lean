import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Local resampling of velocities in three spatial dimensions. -/
noncomputable section
open Real
namespace ClockSlice
abbrev Space := EuclideanSpace ℝ (Fin 3)
def axis (i : Fin 3) : Space := EuclideanSpace.single i 1
def divAt (v : Space → Space) (x : Space) : ℝ :=
  ∑ i : Fin 3, (fderiv ℝ v x (axis i)) i

def sample (U : ℝ × Space → Space) (τ : Space → ℝ) (x : Space) := U (τ x,x)
def slope (τ : Space → ℝ) (x : Space) (i : Fin 3) := fderiv ℝ τ x (axis i)
def accel (U : ℝ × Space → Space) (s : ℝ) (x : Space) := deriv (fun t => U (t,x)) s

theorem split (U : ℝ × Space → Space) (τ : Space → ℝ) (x : Space)
    (hu : DifferentiableAt ℝ U (τ x,x)) (ht : DifferentiableAt ℝ τ x) (i : Fin 3) :
    fderiv ℝ (sample U τ) x (axis i) =
    fderiv ℝ (fun y => U (τ x,y)) x (axis i) + slope τ x i • accel U (τ x) x := by
  have a := (hu.hasFDerivAt.comp (f := fun y => (τ y,y)) x (ht.hasFDerivAt.prodMk (hasFDerivAt_id x))).fderiv
  have b := (hu.hasFDerivAt.comp (f := fun y => (τ x,y)) x ((hasFDerivAt_const (𝕜 := ℝ) (τ x) x).prodMk (hasFDerivAt_id x))).fderiv
  have c := (hu.hasFDerivAt.comp (f := fun t => (t,x)) (τ x) ((hasFDerivAt_id (τ x)).prodMk (hasFDerivAt_const (𝕜 := ℝ) x (τ x)))).hasDerivAt.deriv
  unfold sample accel slope
  simp only [Function.comp_def] at a b c
  rw [a,b,c]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, ← map_smul, ← map_add]
  simp

theorem divergence (U : ℝ × Space → Space) (τ : Space → ℝ) (x : Space)
    (hu : DifferentiableAt ℝ U (τ x,x)) (ht : DifferentiableAt ℝ τ x) :
    divAt (sample U τ) x = divAt (fun y => U (τ x,y)) x +
    ∑ i : Fin 3, slope τ x i * accel U (τ x) x i := by
  unfold divAt
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [split U τ x hu ht]
  simp

theorem momentum (u : ℝ → Space) (τ : ℝ → ℝ) (s : ℝ) (rhs : Space)
    (hu : HasDerivAt u rhs (τ s)) (ht : DifferentiableAt ℝ τ s) :
    deriv (u ∘ τ) s - rhs = (deriv τ s - 1) • rhs := by
  rw [(hu.scomp s ht.hasDerivAt).deriv, sub_smul, one_smul]

theorem rigidity (u : ℝ → Space) (τ : ℝ → ℝ) (s : ℝ) (rhs : Space)
    (hu : HasDerivAt u rhs (τ s)) (ht : DifferentiableAt ℝ τ s)
    (same : deriv (u ∘ τ) s = rhs) (moving : rhs ≠ 0) : deriv τ s = 1 := by
  have e := momentum u τ s rhs hu ht
  rw [same, sub_self, eq_comm, smul_eq_zero] at e
  exact sub_eq_zero.mp (e.resolve_right moving)
/-- Locally rescaled velocity, as for a trajectory under a change of rate. -/
def scaled (U : ℝ × Space → Space) (τ q : Space → ℝ) := q • sample U τ

theorem scaled_divergence (U : ℝ × Space → Space) (τ q : Space → ℝ) (x : Space)
    (hu : DifferentiableAt ℝ U (τ x,x)) (ht : DifferentiableAt ℝ τ x)
    (hq : DifferentiableAt ℝ q x) :
    divAt (scaled U τ q) x = q x * divAt (sample U τ) x +
    ∑ i : Fin 3, slope q x i * U (τ x,x) i := by
  have hs : DifferentiableAt ℝ (sample U τ) x :=
    hu.comp (f := fun y => (τ y,y)) x (ht.prodMk differentiableAt_id)
  unfold divAt scaled
  rw [(hq.hasFDerivAt.smul hs.hasFDerivAt).fderiv, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [slope, sample]

theorem axis_sum (g : Fin 3 → ℝ) (i : Fin 3) (v : ℝ) :
    (∑ j : Fin 3, g j * (v • axis i) j) = g i * v := by
  simp [axis]

/-- Data at one point of a decaying shear, with decay constant k. -/
structure Probe (U : ℝ × Space → Space) (s : ℝ) (x : Space) (i : Fin 3) (k v : ℝ) : Prop where
  smooth : DifferentiableAt ℝ U (s,x)
  solenoidal : divAt (fun y => U (s,y)) x = 0
  value : U (s,x) = v • axis i
  change : accel U s x = (-k*v) • axis i
  visible : v ≠ 0

theorem defect (U : ℝ × Space → Space) (τ q : Space → ℝ) (x : Space)
    (ht : DifferentiableAt ℝ τ x) (hq : DifferentiableAt ℝ q x)
    (i : Fin 3) (k v : ℝ) (p : Probe U (τ x) x i k v) :
    divAt (scaled U τ q) x / v = slope q x i - k*q x*slope τ x i := by
  rw [scaled_divergence U τ q x p.smooth ht hq, divergence U τ x p.smooth ht,
    p.solenoidal, p.change, p.value, axis_sum, axis_sum]
  apply (div_eq_iff p.visible).mpr
  ring

theorem recover (U V : ℝ × Space → Space) (τ q : Space → ℝ) (x : Space)
    (ht : DifferentiableAt ℝ τ x) (hq : DifferentiableAt ℝ q x)
    (i : Fin 3) (k l v w : ℝ) (a : Probe U (τ x) x i k v) (b : Probe V (τ x) x i l w) :
    divAt (scaled U τ q) x / v - divAt (scaled V τ q) x / w =
      (l-k)*q x*slope τ x i := by
  rw [defect U τ q x ht hq i k v a, defect V τ q x ht hq i l w b]
  ring

theorem two_rates (U V : ℝ × Space → Space) (τ q : Space → ℝ) (x : Space)
    (ht : DifferentiableAt ℝ τ x) (hq : DifferentiableAt ℝ q x)
    (i : Fin 3) (k l v w : ℝ) (a : Probe U (τ x) x i k v) (b : Probe V (τ x) x i l w)
    (diff : l ≠ k) (pos : 0 < q x)
    (du : divAt (scaled U τ q) x = 0) (dv : divAt (scaled V τ q) x = 0) :
    slope τ x i = 0 ∧ slope q x i = 0 := by
  have e := recover U V τ q x ht hq i k l v w a b
  rw [du,dv,zero_div,zero_div,sub_zero,eq_comm,mul_eq_zero] at e
  have z := e.resolve_left (mul_ne_zero (sub_ne_zero.mpr diff) pos.ne')
  have d := defect U τ q x ht hq i k v a
  rw [du,zero_div,z,mul_zero,sub_zero] at d
  exact ⟨z,d.symm⟩
/-- At a crest the transverse cosine derivative vanishes. Orthogonality of
the wave vector and polarization is needed for the global fluid solution. -/
def shear (i j : Fin 3) (k m c : ℝ) (z : ℝ × Space) : Space :=
  (exp (-k*z.1) * cos (m*(z.2 j-c))) • axis i

theorem crest (i j : Fin 3) (k m s : ℝ) (x : Space) :
    Probe (shear i j k m (x j)) s x i k (exp (-k*s)) := by
  have hj : Differentiable ℝ (fun y : Space => y j) :=
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).differentiable
  constructor
  · unfold shear
    have hz : Differentiable ℝ (fun z : ℝ × Space => z.2 j) := hj.comp differentiable_snd
    fun_prop
  · have h := ((((hj x).hasFDerivAt.sub_const (x j)).const_mul m).cos.const_mul
      (exp (-k*s))).smul_const (axis i)
    unfold divAt shear
    rw [h.fderiv]
    simp
  · simp [shear]
  · have h := (((hasDerivAt_id' s).const_mul (-k)).exp.smul_const (axis i)).deriv
    unfold accel shear
    simp only [sub_self,mul_zero,cos_zero,mul_one]
    rw [h]
    ring_nf
  · exact (exp_pos _).ne'

/-- The scalar heat equation for the one nonzero component of a transverse shear. -/
def wave (ν m c t y : ℝ) := exp (-(ν*m^2)*t) * cos (m*(y-c))

theorem heat (ν m c t y : ℝ) :
    deriv (fun s => wave ν m c s y) t =
      ν * deriv (fun z => deriv (wave ν m c t) z) y := by
  have d (z : ℝ) : deriv (wave ν m c t) z =
      exp (-(ν*m^2)*t) * (-sin (m*(z-c)) * (m*1)) :=
    (((((hasDerivAt_id' z).sub_const c).const_mul m).cos).const_mul _).deriv
  unfold wave at *
  simp_rw [d]
  rw [((((hasDerivAt_id' t).const_mul (-(ν*m^2))).exp).mul_const _).deriv,
    show deriv (fun z => exp (-(ν*m^2)*t) * (-sin (m*(z-c)) * (m*1))) y = _ from (((((((hasDerivAt_id' y).sub_const c).const_mul m).sin).neg).mul_const (m*1)).const_mul (exp (-(ν*m^2)*t))).deriv]
  ring

theorem shear_test (i j : Fin 3) (τ q : Space → ℝ) (x : Space)
    (ht : DifferentiableAt ℝ τ x) (hq : DifferentiableAt ℝ q x) (pos : 0 < q x)
    (du : divAt (scaled (shear i j 1 (2*π) (x j)) τ q) x = 0)
    (dv : divAt (scaled (shear i j 4 (4*π) (x j)) τ q) x = 0) :
    slope τ x i = 0 ∧ slope q x i = 0 :=
  two_rates _ _ τ q x ht hq i 1 4 _ _ (crest i j 1 (2*π) (τ x) x)
    (crest i j 4 (4*π) (τ x) x) (by norm_num) pos du dv

end ClockSlice
#print axioms ClockSlice.split
#print axioms ClockSlice.divergence
#print axioms ClockSlice.momentum
#print axioms ClockSlice.rigidity
#print axioms ClockSlice.scaled_divergence
#print axioms ClockSlice.axis_sum
#print axioms ClockSlice.defect
#print axioms ClockSlice.recover
#print axioms ClockSlice.two_rates
#print axioms ClockSlice.crest
#print axioms ClockSlice.heat
#print axioms ClockSlice.shear_test
