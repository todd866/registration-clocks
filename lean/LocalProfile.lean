import ProfileClock

noncomputable section
open Real Set ClockSlice ProfileClock Filter
open scoped Topology
namespace LocalProfile

def radius (s : ℝ) := exp (-s/2)
def site (s : ℝ) (y : Space) := radius s • y
def waveAt (W : ℝ → Space → Space) (s : ℝ) (x : Space) :=
  W s ((radius s)⁻¹ • x)

theorem fixed_site (W : ℝ → Space → Space) (a z : ℝ) (y : Space) :
    waveAt W (a+z) (site a y) = W (a+z) (exp (z/2) • y) := by
  unfold waveAt site radius
  rw [smul_smul,← exp_neg,← exp_add]
  congr 3
  ring

variable {W : ℝ → Space → Space} {P : ℝ} {R : Space ≃ₗᵢ[ℝ] Space}

/-- A different fixed spatial site for each return. Each site stays still
throughout its own window. -/
theorem sites (h : Profile W P R) (joint : Continuous (fun p : ℝ × Space => W p.1 p.2)) :
    ∃ a c δ B : ℝ, 0 < c ∧ 0 < δ ∧ δ ≤ P ∧
    ∀ n : ℕ, ∃ x : Space, ‖x‖ = radius (a+n*P)*B ∧
    ∀ z ∈ Icc 0 δ, c ≤ ‖waveAt W (a+n*P+z) x‖ := by
  obtain ⟨a,y,hy⟩ := h.nonzero
  let c := ‖W a y‖/2
  have hp := norm_pos_iff.mpr hy
  have hcont : Continuous (fun z : ℝ => ‖W (a+z) (exp (z/2) • y)‖) :=
    (joint.comp (show Continuous (fun z : ℝ => (a+z,exp (z/2) • y)) by fun_prop)).norm
  have ev := hcont.continuousAt (x := 0) |>.eventually
    (lt_mem_nhds (show c < ‖W (a+0) (exp (0/2) • y)‖ by simp [c,hy]))
  obtain ⟨r,hr,br⟩ := Metric.mem_nhds_iff.mp ev
  let δ := min (r/2) P
  have aux (n : ℕ) : ∃ v : Space, ‖v‖ = ‖y‖ ∧
      ∀ z ∈ Icc 0 δ, c ≤ ‖W (a+n*P+z) (exp (z/2) • v)‖ := by
    induction n with
    | zero =>
      refine ⟨y,rfl,fun z hz => ?_⟩
      rw [Nat.cast_zero,zero_mul,add_zero]
      refine le_of_lt (br ?_)
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hz.1]
      linarith [hz.2,show δ ≤ r/2 from min_le_left _ _]
    | succ n ih =>
      obtain ⟨v,hv,b⟩ := ih
      refine ⟨R v,(R.norm_map v).trans hv,fun z hz => ?_⟩
      push_cast
      rw [show a+((n:ℝ)+1)*P+z=a+n*P+z+P by ring,h.repeat_rot,
        map_smul,R.symm_apply_apply,R.norm_map]
      exact b z hz
  refine ⟨a,c,δ,‖y‖,by unfold c; positivity,lt_min (by positivity) h.period,min_le_right _ _,?_⟩
  intro n
  obtain ⟨v,hv,b⟩ := aux n
  refine ⟨site (a+n*P) v,?_,fun z hz => ?_⟩
  · unfold site radius
    rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le,hv]
  · rw [fixed_site]
    exact b z hz

/-- Even allowing different clocks at every site, persistent visibility costs
a positive duration. m is the transformed mass density. A maps similarity
time to observer time at this fixed site. -/
theorem cost (A m v w : ℝ → ℝ) (c δ L M : ℝ)
    (_hc : 0 < c) (hd : 0 < δ) (hl : 0 < L) (hm : 0 < M)
    (ha : Differentiable ℝ A) (rate : ∀ z, 0 < deriv A z)
    (visible : ∀ z ∈ Icc 0 δ, c ≤ w z)
    (scaled : ∀ z ∈ Icc 0 δ, 0 < m z ∧ m z ≤ M ∧ v z ≤ L ∧
      w z = deriv A z * (m z * v z)) :
    c*δ/(M*L) ≤ A δ - A 0 := by
  have bound (z : ℝ) (hz : z ∈ interior (Icc 0 δ)) : c/(M*L) ≤ deriv A z := by
    obtain ⟨mp,mu,vu,e⟩ := scaled z (interior_subset hz)
    rw [div_le_iff₀ (by positivity : 0 < M*L)]
    refine (visible z (interior_subset hz)).trans ?_
    rw [e]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left vu mp.le).trans
      (mul_le_mul_of_nonneg_right mu hl.le)) (rate z).le
  have b := (convex_Icc 0 δ).mul_sub_le_image_sub_of_le_deriv
    ha.continuous.continuousOn ha.differentiableOn bound 0 (left_mem_Icc.mpr hd.le)
      δ (right_mem_Icc.mpr hd.le) hd.le
  rwa [sub_zero,div_mul_eq_mul_div] at b

theorem separated (A : ℕ → ℝ → ℝ) (δ d S : ℝ) (hd : 0 < d)
    (b : ∀ n, d ≤ A n δ - A n 0)
    (start : Tendsto (fun n => A n 0) atTop (𝓝 S)) :
    ¬ Tendsto (fun n => A n δ) atTop (𝓝 S) := by
  intro finish
  have h : d ≤ S-S := ge_of_tendsto' (finish.sub start) b
  linarith
/-- A uniform local duration lower bound for a family of spatial clocks.
V is recorded speed, m is slice density, both evaluated at matching events. -/
theorem local_obstruction (h : Profile W P R)
    (joint : Continuous (fun p : ℝ × Space => W p.1 p.2))
    (A m V : Space → ℝ → ℝ)
    (ha : ∀ x, Differentiable ℝ (A x)) (rate : ∀ x s, 0 < deriv (A x) s)
    (core : ∀ D : ℝ, ∃ L M : ℝ, 0 < L ∧ 0 < M ∧
      ∀ x s, ‖x‖ ≤ radius s * D → 0 < m x s ∧ m x s ≤ M ∧ V x s ≤ L*radius s ∧
      radius s * ‖waveAt W s x‖ = deriv (A x) s * (m x s * V x s)) :
    ∃ a δ B d : ℝ, 0 < δ ∧ δ ≤ P ∧ 0 < d ∧ ∀ n : ℕ, ∃ x : Space,
      ‖x‖ = radius (a+n*P)*B ∧ d ≤ A x (a+n*P+δ) - A x (a+n*P) := by
  obtain ⟨a,c,δ,B,hc,hd,hP,win⟩ := sites h joint
  obtain ⟨L,M,hl,hm,data⟩ := core (exp (P/2) * |B|)
  refine ⟨a,δ,B,c*δ/(M*L),hd,hP,by positivity,fun n => ?_⟩
  obtain ⟨x,hx,vis⟩ := win n
  let b := a+(n:ℝ)*P
  let f := fun z : ℝ => A x (b+z)
  have df (z : ℝ) : HasDerivAt f (deriv (A x) (b+z)) z := by
    simpa only [Function.comp_def,mul_one] using
      ((ha x (b+z)).hasDerivAt.comp z ((hasDerivAt_id' z).const_add b))
  have ineq := cost f (fun z => m x (b+z)) (fun z => V x (b+z)/radius (b+z))
    (fun z => ‖waveAt W (b+z) x‖) c δ L M hc hd hl hm
    (fun z => (df z).differentiableAt) (fun z => (df z).deriv.symm ▸ rate x (b+z)) vis
    (by
      intro z hz
      have inside : ‖x‖ ≤ radius (b+z) * (exp (P/2)*|B|) := by
        have eq : radius b = radius (b+z) * exp (z/2) := by
          unfold radius
          rw [← exp_add]
          congr 1
          ring
        change ‖x‖ = radius b*B at hx
        rw [hx,eq,mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left (le_abs_self B) (exp_pos (z/2)).le).trans
            (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [hz.2])) (abs_nonneg B))) (exp_pos _).le
      obtain ⟨mp,mu,vu,e⟩ := data x (b+z) inside
      have rp : 0 < radius (b+z) := exp_pos _
      refine ⟨mp,mu,(div_le_iff₀ rp).mpr vu,?_⟩
      rw [(df z).deriv,← mul_div_assoc,← mul_div_assoc,eq_div_iff rp.ne',mul_comm]
      exact e)
  exact ⟨x,hx,by simpa [f,b] using ineq⟩

end LocalProfile
#print axioms LocalProfile.fixed_site
#print axioms LocalProfile.sites
#print axioms LocalProfile.cost
#print axioms LocalProfile.separated
#print axioms LocalProfile.local_obstruction
