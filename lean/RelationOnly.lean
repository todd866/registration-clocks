import BeatClock

/-! A static comparison. No dynamics, durations, site locations or order on labels. -/
noncomputable section
open Real
namespace RelationOnly

theorem reference_matters :
    BeatClock.response 0 π = 0 ∧ BeatClock.response (π/2) (π+π/2) = 1/4 := by
  norm_num [BeatClock.response, BeatClock.gate, cos_add]

/-- c represents the inner product of the two unit phase vectors.
The floor is a modelling choice, not a time increment. -/
def weight (c : ℝ) := 1 + min 0 c / 2
def pair (a b : ℝ) := weight (cos (b-a))

theorem bounds (a b : ℝ) : 1/2 ≤ pair a b ∧ pair a b ≤ 1 := by
  have h : (-1:ℝ) ≤ min 0 (cos (b-a)) := le_min (by norm_num) (neg_one_le_cos _)
  unfold pair weight
  constructor <;> linarith [min_le_left (0:ℝ) (cos (b-a))]

theorem shift (a b d : ℝ) : pair (a+d) (b+d) = pair a b := by
  simp [pair]

theorem swap (a b : ℝ) : pair b a = pair a b := by
  unfold pair
  rw [show a-b = -(b-a) by ring, cos_neg]

theorem reflect (a b : ℝ) : pair (-a) (-b) = pair a b := by
  unfold pair
  rw [show -b - -a = -(b-a) by ring,cos_neg]

variable {I J : Type*}

def score (a b : I → ℝ) := ⨅ F : Finset I, ∏ i ∈ F, pair (a i) (b i)

theorem nonneg (a b : I → ℝ) : 0 ≤ score a b :=
  le_ciInf fun _ => Finset.prod_nonneg fun i _ =>
    le_trans (by norm_num : (0:ℝ) ≤ 1/2) (bounds (a i) (b i)).1

theorem test (a b : I → ℝ) (F : Finset I) : score a b ≤ ∏ i ∈ F, pair (a i) (b i) := by
  apply ciInf_le
  refine ⟨0,?_⟩
  rintro _ ⟨s,rfl⟩
  exact Finset.prod_nonneg fun i _ => le_trans (by norm_num : (0:ℝ) ≤ 1/2) (bounds (a i) (b i)).1

theorem independent_origins (a b d : I → ℝ) :
    score (fun i => a i + d i) (fun i => b i + d i) = score a b := by
  simp only [score,shift]

theorem restrict_le (a b : I → ℝ) (e : J ↪ I) :
    score a b ≤ score (a ∘ e) (b ∘ e) := by
  refine le_ciInf fun F => ?_
  simpa only [Finset.prod_map,Function.comp_apply] using test a b (F.map e)

theorem relabel (a b : I → ℝ) (e : J ≃ I) :
    score (a ∘ e) (b ∘ e) = score a b := by
  refine le_antisymm ?_ (restrict_le a b e.toEmbedding)
  simpa [Function.comp_def] using restrict_le (a ∘ e) (b ∘ e) e.symm.toEmbedding

theorem finite_floor [Fintype I] (a b : I → ℝ) :
    (1/2:ℝ)^(Fintype.card I) ≤ score a b := by
  refine le_ciInf fun F => ?_
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (Finset.card_le_univ F)
  refine h.trans ?_
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => (bounds (a i) (b i)).1

theorem vanishes (a b : I → ℝ)
    (h : ∀ n : ℕ, ∃ F : Finset I, F.card = n ∧ ∀ i ∈ F, cos (b i-a i) ≤ -1/2) :
    score a b = 0 := by
  refine le_antisymm ?_ (nonneg a b)
  apply ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num))
  intro n
  obtain ⟨F,rfl,hF⟩ := h n
  refine (test a b F).trans ?_
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun i _ => le_trans (by norm_num : (0:ℝ) ≤ 1/2)
    (bounds (a i) (b i)).1) ?_
  intro i hi
  unfold pair weight
  linarith [min_le_right (0:ℝ) (cos (b i-a i)),hF i hi]

/-- Traversability in both directions cannot select a strict time direction. -/
theorem reversible_flat (edge : I → I → Prop) (rev : ∀ i j, edge i j → edge j i)
    (t : I → ℝ) (inc : ∀ i j, edge i j → t i ≤ t j) (i j : I) (e : edge i j) :
    t i = t j := le_antisymm (inc i j e) (inc j i (rev i j e))

end RelationOnly
#print axioms RelationOnly.reference_matters
#print axioms RelationOnly.bounds
#print axioms RelationOnly.shift
#print axioms RelationOnly.swap
#print axioms RelationOnly.reflect
#print axioms RelationOnly.nonneg
#print axioms RelationOnly.test
#print axioms RelationOnly.independent_origins
#print axioms RelationOnly.restrict_le
#print axioms RelationOnly.relabel
#print axioms RelationOnly.finite_floor
#print axioms RelationOnly.vanishes
#print axioms RelationOnly.reversible_flat
