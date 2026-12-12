import BeatReturn

/-! No band, product rule or frequency independence is needed here. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace BeatClock

def rotate (ω : State) (p : Screen × ℝ) : Screen := fun j =>
  ((p.1 j).1*cos (ω j*p.2) - (p.1 j).2*sin (ω j*p.2),
   (p.1 j).2*cos (ω j*p.2) + (p.1 j).1*sin (ω j*p.2))

theorem visits (ω x : State) (F : Screen → ℝ)
    (hc : ContinuousAt F (showPhase x)) (hp : 0 < F (showPhase x)) :
    ∃ d : ℝ, 0 < d ∧ ∀ A : ℝ, ∃ s ≥ A, ∀ t ∈ Icc s (s+d),
      F (showPhase x)/2 ≤ F (showPhase (flow ω t x)) := by
  obtain ⟨u,hu,_,hr⟩ := returns ω x
  have rot : Continuous (rotate ω) := by unfold rotate; fun_prop
  have eq : rotate ω (showPhase x,0) = showPhase x := by ext j <;> simp [rotate]
  have cv : Tendsto (fun p : ℕ × ℝ => (showPhase (flow ω (u p.1) x), p.2))
      (atTop ×ˢ 𝓝 0) (𝓝 (showPhase x, (0:ℝ))) := by
    exact (hr.comp tendsto_fst).prodMk_nhds tendsto_snd
  have rc := (rot.tendsto _).comp cv
  rw [eq] at rc
  have ev := (hc.tendsto.comp rc).eventually (lt_mem_nhds (show F (showPhase x)/2 < F (showPhase x) by linarith))
  obtain ⟨pa,ha,pb,hb,hv⟩ := eventually_prod_iff.mp ev
  obtain ⟨r,pr,br⟩ := Metric.mem_nhds_iff.mp hb
  refine ⟨r/2,by positivity,fun A => ?_⟩
  obtain ⟨n,an,hn⟩ := (ha.and (hu.eventually (eventually_ge_atTop A))).exists
  refine ⟨u n,hn,fun t ht => ?_⟩
  have bt : pb (t-u n) := by
    apply br
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2]
  have v : F (showPhase x)/2 < F (rotate ω (showPhase (flow ω (u n) x), t-u n)) := hv an bt
  have iden : rotate ω (showPhase (flow ω (u n) x), t-u n) = showPhase (flow ω t x) := by
    have idflow : flow ω t x = flow ω (t-u n) (flow ω (u n) x) := by
      rw [flow_add, add_sub_cancel]
    rw [idflow]
    ext j <;> simp [rotate, showPhase, flow, cos_add, sin_add]
  rw [iden] at v
  exact v.le

theorem sensor_unbounded (ω x : State) (F : Screen → ℝ)
    (hc : Continuous F) (hp : 0 < F (showPhase x)) (hf : ∀ y, 0 ≤ F y) (M : ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ M < ∫ t in (0:ℝ)..T, F (showPhase (flow ω t x)) := by
  obtain ⟨d,hd,vis⟩ := visits ω x F hc.continuousAt hp
  let f := fun t : ℝ => F (showPhase (flow ω t x))
  let c := F (showPhase x)/2
  have cf : Continuous f := by
    refine hc.comp (f := fun t => showPhase (flow ω t x)) ?_
    unfold showPhase flow
    fun_prop
  have hi := cf.intervalIntegrable (μ := volume)
  have enough (n : ℕ) : ∃ T : ℝ, 0 ≤ T ∧ n*(d*c) ≤ ∫ t in (0:ℝ)..T, f t := by
    induction n with
    | zero => exact ⟨0, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨T,hT,hA⟩ := ih
      obtain ⟨s,hs,vs⟩ := vis T
      have more := intervalIntegral.integral_nonneg (f := f) (μ := volume) hs (fun t _ => hf _)
      have inc := intervalIntegral.integral_mono_on (show s ≤ s+d by linarith)
        (intervalIntegrable_const (μ := volume) (c := c)) (hi s (s+d)) vs
      rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at inc
      refine ⟨s+d,by linarith,?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s (s+d)),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi T s)]
      push_cast
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (M/(d*c))
  obtain ⟨T,hT,h⟩ := enough n
  exact ⟨T,hT,lt_of_lt_of_le ((div_lt_iff₀ (show 0 < d*c by unfold c; positivity)).mp hn) h⟩
end BeatClock

#print axioms BeatClock.visits
#print axioms BeatClock.sensor_unbounded
