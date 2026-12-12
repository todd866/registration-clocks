import PrimeWindow

/-! A state-only recruitment rule, locally restricted to finite pools near
a compact set of possible late states, cannot reproduce exponentially
shrinking cycle increments. No independence assumption on initial phases. -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology
namespace PrimeWindow

variable {X : Type*} [TopologicalSpace X] {K : Set X} {z : ℝ → X}
    {A : X → Finset ℕ}

/-- Local control of the identities of the oscillators implies an eventual
finite pool, even if the active subset changes discontinuously. -/
theorem finite_pool (hk : IsCompact K) (hz : Tendsto z atTop (𝓝ˢ K))
    (ha : ∀ x ∈ K, ∃ U : Finset ℕ, ∀ᶠ y in 𝓝 x, A y ⊆ U) :
    ∃ U : Finset ℕ, ∀ᶠ s in atTop, A (z s) ⊆ U := by
  classical
  choose V hv using ha
  obtain ⟨I,hI⟩ := hk.elim_nhds_subcover_nhdsSet'
    (fun x hx => {y | A y ⊆ V x hx}) hv
  refine ⟨I.biUnion (fun i => V i.1 i.2), ?_⟩
  filter_upwards [hz.eventually (eventually_mem_set.mpr hI)] with s hs
  obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.mp hs
  exact fun _ hj => Finset.mem_biUnion.mpr ⟨i, hi, h hj⟩

/-- The gate's integrated progress must eventually exceed *every* fixed
multiple of the shrinking increment. This also rules out matching only
along any unbounded sequence of cycle starts. -/
theorem compact_obstruction (hk : IsCompact K) (hz : Tendsto z atTop (𝓝ˢ K))
    (ha : ∀ x ∈ K, ∃ U : Finset ℕ, ∀ᶠ y in 𝓝 x, A y ⊆ U)
    (w b : ℕ → ℝ) (hw : ∀ i, 0 < w i) (C : ℝ) {P : ℝ} (hP : 0 < P)
    (hf : ∀ s, IntervalIntegrable (fun x => value w b (A (z x)) x) volume s (s+P)) :
    ∀ᶠ s in atTop, P*exp (C-s) < ∫ x in s..s+P, value w b (A (z x)) x := by
  obtain ⟨U,hU⟩ := finite_pool hk hz ha
  obtain ⟨s₀,h₀⟩ := eventually_atTop.1 hU
  let L := ∑ i ∈ U, (P+π/w i)*log 4
  filter_upwards [eventually_ge_atTop s₀, eventually_gt_atTop (C+L/P)] with s hs h
  by_contra! hbad
  have hsub : ∀ x ∈ Icc s (s+P), A (z x) ⊆ U := fun x hx => h₀ x (hs.trans hx.1)
  rw [show C-s = -(s-C) by ring] at hbad
  have hcost : P*(s-C) ≤ L :=
    recruitment w b U hP (fun i _ => hw i) (fun x => A (z x)) hsub (hf s) hbad
  have ht : L/P < s-C := by linarith
  linarith [(div_lt_iff₀ hP).mp ht]

end PrimeWindow

#print axioms PrimeWindow.finite_pool
#print axioms PrimeWindow.compact_obstruction
