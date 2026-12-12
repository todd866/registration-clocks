import ClockBalance
import Mathlib.Analysis.Normed.Module.RCLike.Real

noncomputable section
open Real Set ClockSlice ClockBalance
namespace ProfileClock

/-- The nonzero, decaying, recurrent part of a similarity profile.
No equation, numerical data or spectral assumptions are needed. -/
structure Profile (W : ℝ → Space → Space) (P : ℝ) (R : Space ≃ₗᵢ[ℝ] Space) : Prop where
  period : 0 < P
  cont : ∀ y, Continuous (fun s => W s y)
  repeat_rot : ∀ s y, W (s+P) y = R (W s (R.symm y))
  nonzero : ∃ s y, W s y ≠ 0
  decay : ∃ C : ℝ, ∀ s y, ‖W s y‖ ≤ C/(1+‖y‖)

variable {W : ℝ → Space → Space} {P : ℝ} {R : Space ≃ₗᵢ[ℝ] Space}

theorem contrast (h : Profile W P R) :
    ∃ s y z, 0 < dist (W s y) (W s z) := by
  obtain ⟨s,y,hy⟩ := h.nonzero
  obtain ⟨C,b⟩ := h.decay
  have hp := norm_pos_iff.mpr hy
  obtain ⟨z,hz⟩ := exists_norm_eq Space (abs_nonneg (C/‖W s y‖))
  have le : C/‖W s y‖ ≤ ‖z‖ := hz.symm ▸ le_abs_self _
  have small : ‖W s z‖ < ‖W s y‖ := by
    apply lt_of_le_of_lt (b s z)
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_le_iff₀ hp).mp le]
  exact ⟨s,y,z,dist_pos.mpr (fun e => small.ne (congrArg norm e.symm))⟩

theorem windows (h : Profile W P R) :
    ∃ a δ c D : ℝ, 0 < δ ∧ δ ≤ P ∧ 0 < c ∧ 0 < D ∧
    ∀ n : ℕ, ∀ s ∈ Icc (a+n*P) (a+n*P+δ),
      ∃ y z, dist y z = D ∧ c ≤ dist (W s y) (W s z) := by
  obtain ⟨a,y,z,hp⟩ := contrast h
  let c := dist (W a y) (W a z)/2
  have hc : 0 < c := by unfold c; linarith
  have hd : 0 < dist y z := dist_pos.mpr fun e => (dist_pos.mp hp) (by rw [e])
  have ev := ((h.cont y).dist (h.cont z)).continuousAt.eventually
    (lt_mem_nhds (show c < dist (W a y) (W a z) by unfold c; linarith))
  obtain ⟨r,hr,br⟩ := Metric.mem_nhds_iff.mp ev
  let δ := min (r/2) P
  refine ⟨a,δ,c,dist y z,lt_min (by positivity) h.period,min_le_right _ _,hc,hd,?_⟩
  intro n
  induction n with
  | zero =>
    intro s hs
    simp only [Nat.cast_zero,zero_mul,add_zero] at hs
    refine ⟨y,z,rfl,le_of_lt (br ?_)⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith [hs.2,show δ ≤ r/2 from min_le_left _ _]
  | succ n ih =>
    intro s hs
    push_cast at hs
    obtain ⟨u,v,d,l⟩ := ih (s-P) ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have eq (w : Space) : W s (R w) = R (W (s-P) w) := by
      simpa using h.repeat_rot (s-P) (R w)
    refine ⟨R u,R v,(R.isometry.dist_eq u v).trans d,?_⟩
    rw [eq,eq,R.isometry.dist_eq]
    exact l

/-- A common increasing clock cannot compress an exact recurrent profile to
finite duration while keeping the velocity per clock unit uniformly Lipschitz.
The scaling identity is evaluated only at matching times and spatial sites. -/
theorem obstruction (h : Profile W P R)
    (A r : ℝ → ℝ) (V : ℝ → Space → Space) (L : ℝ) (hl : 0 < L)
    (ha : Differentiable ℝ A) (hp : ∀ s, 0 < deriv A s) (hr : ∀ s, 0 < r s)
    (mapV : ∀ s y, deriv A s • V (A s) (r s • y) = r s • W s y)
    (lip : ∀ t y z, dist (V t y) (V t z) ≤ L * dist y z) (S : ℝ) :
    ∃ s, S < A s := by
  obtain ⟨a,δ,c,D,hδ,hP,hc,hD,win⟩ := windows h
  let left := fun n : ℕ => a+n*P
  let right := fun n => left n+δ
  have mono : Monotone A := monotone_of_deriv_nonneg ha fun s => (hp s).le
  have sep (n : ℕ) : A (right n) ≤ A (left (n+1)) := by
    apply mono
    unfold right left
    push_cast
    linarith
  have len (n : ℕ) : c*δ ≤ L*D*(A (right n)-A (left n)) := by
    have bound (s : ℝ) (hs : s ∈ interior (Icc (left n) (right n))) :
        c/(L*D) ≤ deriv A s := by
      obtain ⟨y,z,d,b⟩ := win n s (interior_subset hs)
      have e := mul_le_mul_of_nonneg_left (lip (A s) (r s • y) (r s • z)) (hp s).le
      rw [← Real.norm_of_nonneg (hp s).le, ← dist_smul₀, mapV, mapV,
        dist_smul₀,dist_smul₀,Real.norm_of_nonneg (hr s).le,Real.norm_of_nonneg (hp s).le,d] at e
      apply (div_le_iff₀ (by positivity : 0 < L*D)).mpr
      apply le_of_mul_le_mul_left _ (hr s)
      linarith [mul_le_mul_of_nonneg_left b (hr s).le]
    have ab : left n ≤ right n := by unfold right; linarith
    have v := (convex_Icc (left n) (right n)).mul_sub_le_image_sub_of_le_deriv
      ha.continuous.continuousOn ha.differentiableOn bound _ (left_mem_Icc.mpr ab)
        _ (right_mem_Icc.mpr ab) ab
    rw [show right n-left n=δ by unfold right; ring, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity : 0 < L*D)] at v
    linarith
  obtain ⟨n,hn⟩ := recurring (fun n => A (left n)) (fun n => A (right n)) (c*δ)
    (L*D) (by positivity) (by positivity) sep len S
  exact ⟨right n,hn⟩
end ProfileClock
#print axioms ProfileClock.contrast
#print axioms ProfileClock.windows
#print axioms ProfileClock.obstruction
