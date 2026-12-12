import BeatLimit

/-! Phase recurrence and the price of a bounded record. -/
noncomputable section
open Set Filter Real
open scoped Topology
namespace BeatClock

abbrev Screen := ℕ → ℝ × ℝ
def showPhase (x : State) : Screen := fun i => (cos (x i), sin (x i))

/-- Arbitrarily late times at which every fixed finite group of phases
is as close as desired to the initial configuration. -/
theorem returns (ω x : State) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ (∀ n, 0 ≤ t n) ∧
      Tendsto (fun n => showPhase (flow ω (t n) x)) atTop (𝓝 (showPhase x)) := by
  let u := fun n : ℕ => showPhase (flow ω (n:ℝ) x)
  let box := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
  have hk : IsCompact {y : Screen | ∀ i, y i ∈ box} :=
    isCompact_pi_infinite fun _ => isCompact_Icc.prod isCompact_Icc
  have hx : ∀ n : ℕ, u n ∈ {y : Screen | ∀ i, y i ∈ box} := fun n i =>
    ⟨⟨neg_one_le_cos _, cos_le_one _⟩, ⟨neg_one_le_sin _, sin_le_one _⟩⟩
  obtain ⟨a,_,φ,hφ,hconv⟩ := hk.tendsto_subseq hx
  let j := fun n => n + φ n
  let t := fun n => (φ (j n):ℝ) - φ n
  have lower (n : ℕ) : (n:ℝ) ≤ t n := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast (show n+φ n ≤ φ (j n) from hφ.id_le (j n))
  have hj : Tendsto j atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_right n (φ n)) tendsto_id
  refine ⟨t,tendsto_atTop_mono lower tendsto_natCast_atTop_atTop,fun n => (Nat.cast_nonneg n).trans (lower n),
    tendsto_pi_nhds.mpr ?_⟩
  intro i
  let z := fun n => (flow ω (φ n:ℝ) x) i
  have c : Tendsto (fun n => cos (z n)) atTop (𝓝 (a i).1) := continuous_fst.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hconv i)
  have s : Tendsto (fun n => sin (z n)) atTop (𝓝 (a i).2) := continuous_snd.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hconv i)
  have one : (a i).1 * (a i).1 + (a i).2 * (a i).2 = 1 := by
    apply tendsto_nhds_unique ((c.mul c).add (s.mul s))
    simpa only [← sq, cos_sq_add_sin_sq] using
      (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ)))
  have cc : Tendsto (fun n => cos (z (j n) - z n)) atTop (𝓝 1) := by
    simp only [cos_sub]
    exact one ▸ (((c.comp hj).mul c).add ((s.comp hj).mul s))
  have ss : Tendsto (fun n => sin (z (j n) - z n)) atTop (𝓝 0) := by
    simp only [sin_sub]
    have h := ((s.comp hj).mul c).sub ((c.comp hj).mul s)
    rw [mul_comm (a i).2, sub_self] at h
    exact h
  have eq (n : ℕ) : flow ω (t n) x i = x i + (z (j n) - z n) := by
    simp only [flow,t,z]
    ring
  simp only [showPhase, eq, cos_add, sin_add]
  have cp := (cc.const_mul (cos (x i))).sub (ss.const_mul (sin (x i)))
  have sp := (cc.const_mul (sin (x i))).add (ss.const_mul (cos (x i)))
  simpa using cp.prodMk_nhds sp

/-- On the same orbit, every product-continuous scalar readout incurs
uniform error at least 1/2. The constant 1/2 attains this bound. -/
theorem precision {ω x : State} (h : Band ω x) (F : Screen → ℝ)
    (hc : ContinuousAt F (showPhase x)) {ε : ℝ}
    (ha : ∀ t : ℝ, 0 ≤ t → |F (showPhase (flow ω t x)) - rate (flow ω t x)| ≤ ε) :
    1/2 ≤ ε := by
  obtain ⟨t,ht,hp,hr⟩ := returns ω x
  have lim : Tendsto (fun n => exp (3-t n)) atTop (𝓝 0) := by
    simp only [sub_eq_add_neg, exp_add]
    simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul (exp 3))
  have bound : F (showPhase x) ≤ ε+0 := by
    refine le_of_tendsto_of_tendsto' (hc.tendsto.comp hr) (tendsto_const_nhds.add lim) ?_
    intro n
    change F (showPhase (flow ω (t n) x)) ≤ ε + exp (3-t n)
    linarith [(abs_le.mp (ha (t n) (hp n))).2, envelope h (t n)]
  have hi := ha 0 le_rfl
  have h0 : flow ω 0 x = x := by ext i; simp [flow]
  rw [h0, start h] at hi
  linarith [(abs_le.mp hi).1]

end BeatClock

#print axioms BeatClock.returns
#print axioms BeatClock.precision
