import RecordOrder
import RelationOnly

/-! Labelled comparison outcomes are retained individually. The single
product score would discard further information. -/
namespace PairKnowledge
open Real RelationOnly

variable {V I G H : Type*}

structure Family (V I : Type*) where
  left : I → V
  right : I → V
  distinct : ∀ i, left i ≠ right i
  unique : ∀ i j, left i = left j → right i = right j → i = j
  forward : ∀ i j, left i = right j → right i ≠ left j

def read (E : Family V I) (f : G → G → H) (x : V → G) (i : I) :=
  f (x (E.left i)) (x (E.right i))

def determines (E : Family V I) (f : G → G → H) (A B : Set I) :=
  ∀ x y, (∀ i ∈ B, read E f x i = read E f y i) → ∀ i ∈ A, read E f x i = read E f y i

/-- Two settings look identical against a background, but differ when compared
with the first setting. All other labels can occupy that background. -/
structure Ambiguous (f : G → G → H) (a b c : G) : Prop where
  same : f a c = f b c
  reverse : f c a = f c b
  visible : f a a ≠ f a b

theorem isolate (E : Family V I) (f : G → G → H) {a b c : G}
    (h : Ambiguous f a b c) (i : I) :
    ∃ x y, read E f x i ≠ read E f y i ∧ ∀ j, j ≠ i → read E f x j = read E f y j := by
  classical
  let x := fun v => if v = E.right i then a else if v = E.left i then a else c
  let y := fun v => if v = E.right i then b else if v = E.left i then a else c
  refine ⟨x,y,?_,?_⟩
  · simpa [read,x,y,E.distinct i] using h.visible
  intro j ne
  by_cases l : E.left j = E.right i
  · have r : E.right j ≠ E.right i := fun e => E.distinct j (l.trans e.symm)
    simpa [read,x,y,l,r,E.forward j i l] using h.same
  by_cases r : E.right j = E.right i
  · have d : E.left j ≠ E.left i := fun e => ne (E.unique j i e r)
    simpa [read,x,y,l,r,d] using h.reverse
  simp [read,x,y,l,r]

theorem exact_order (E : Family V I) (f : G → G → H) {a b c : G}
    (h : Ambiguous f a b c) (A B : Set I) : determines E f A B ↔ A ⊆ B := by
  constructor
  · intro d i hi
    obtain ⟨x,y,ne,eq⟩ := isolate E f h i
    by_contra miss
    exact ne (d x y (fun j hj => eq j (by rintro rfl; exact miss hj)) i hi)
  · exact fun sub _ _ e i hi => e i (sub hi)

theorem antipodes : Ambiguous pair (π/2) (-(π/2)) 0 := by
  constructor
  · simp [pair]
  · simp [pair]
  · unfold pair weight
    rw [show -(π/2)-π/2 = -π by ring]
    norm_num

theorem pair_order (E : Family V I) (A B : Set I) :
    determines E pair A B ↔ A ⊆ B :=
  exact_order E pair antipodes A B

theorem minimum [Fintype I] (E : Family V I) {d : ℕ} (stamp : Set I → Fin d → ℝ)
    (faithful : ∀ A B, (∀ k, stamp A k ≤ stamp B k) ↔ determines E pair A B) :
    Fintype.card I ≤ d :=
  RecordOrder.lower_bound stamp fun A B => (faithful A B).trans (pair_order E A B)

end PairKnowledge
#print axioms PairKnowledge.isolate
#print axioms PairKnowledge.exact_order
#print axioms PairKnowledge.antipodes
#print axioms PairKnowledge.pair_order
#print axioms PairKnowledge.minimum
