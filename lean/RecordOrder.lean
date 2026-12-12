import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Set.Finite.Range
import Mathlib.Algebra.Group.Indicator
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push

/-! What relative phase measurements determine. No dynamics or timestamps. -/
namespace RecordOrder
open Relation
variable {V I : Type*} {G : Type*} [AddCommGroup G]

abbrev Edges (V : Type*) := V → V → Prop

def agrees (E : Edges V) (x y : V → G) :=
  ∀ i j, E i j → x i - x j = y i - y j

/-- Every distinction made by A can also be made by B. -/
def recover (G : Type*) [AddCommGroup G] (A B : Edges V) :=
  ∀ x y : V → G, agrees B x y → agrees A x y

theorem path (E : Edges V) (x y : V → G) (h : agrees E x y)
    {i j : V} (p : EqvGen E i j) : x i - x j = y i - y j := by
  induction p with
  | rel i j e => exact h i j e
  | refl i => simp
  | symm i j _ ih => simpa using congrArg Neg.neg ih
  | trans i j k _ _ a b =>
    calc
      _ = (x i - x j) + (x j - x k) := by abel
      _ = (y i - y j) + (y j - y k) := by rw [a,b]
      _ = _ := by abel

theorem component_shift (E : Edges V) (x y : V → G) :
    agrees E x y ↔ ∀ i j, EqvGen E i j → x i - y i = x j - y j := by
  have swap (a b c d : G) (e : a-b = c-d) : a-c = b-d := by
    calc
      a-c = (a-b)-(c-d)+(b-d) := by abel
      _ = b-d := by rw [e,sub_self,zero_add]
  constructor
  · intro h i j p
    exact swap _ _ _ _ (path E x y h p)
  · intro h i j e
    exact swap _ _ _ _ (h i j (.rel _ _ e))

variable (G) [Nontrivial G]

theorem recover_iff (A B : Edges V) :
    recover G A B ↔ ∀ i j, A i j → EqvGen B i j := by
  classical
  constructor
  · intro h i j a
    by_contra miss
    obtain ⟨g,hg⟩ := exists_ne (0 : G)
    let x : V → G := fun v => if EqvGen B i v then g else 0
    have flat : agrees B x (fun _ => 0) := by
      intro u v e
      have he : EqvGen B u v := .rel _ _ e
      have iffuv : EqvGen B i u ↔ EqvGen B i v :=
        ⟨fun l => .trans _ _ _ l he, fun r => .trans _ _ _ r (.symm _ _ he)⟩
      simp [x, iffuv]
    have bad := h x (fun _ => 0) flat i j a
    simp [x, EqvGen.refl, miss, hg] at bad
  · intro h x y e i j a
    exact path B x y e (h i j a)

theorem redundant (E : Edges V) (i j : V) :
    recover G (fun a b => E a b ∨ (a=i ∧ b=j)) E ↔ EqvGen E i j := by
  rw [recover_iff]
  constructor
  · exact fun h => h i j (Or.inr ⟨rfl,rfl⟩)
  · rintro h a b (e|⟨rfl,rfl⟩)
    · exact .rel _ _ e
    · exact h

def star (e : Option I ↪ V) (S : Set I) : Edges V :=
  fun a b => ∃ i ∈ S, a = e (some i) ∧ b = e none

theorem star_order (e : Option I ↪ V) (A B : Set I) :
    recover G (star e A) (star e B) ↔ A ⊆ B := by
  classical
  constructor
  · intro h i hi
    by_contra miss
    obtain ⟨g,hg⟩ := exists_ne (0 : G)
    let x := fun v => if v = e (some i) then g else 0
    have eq : agrees (star e B) x (fun _ => 0) := by
      rintro _ _ ⟨j,hj,rfl,rfl⟩
      have ne : j ≠ i := by rintro rfl; exact miss hj
      simp [x,ne]
    have bad := h x (fun _ => 0) eq _ _ ⟨i,hi,rfl,rfl⟩
    simp [x,hg] at bad
  · rintro h x y eq _ _ ⟨i,hi,rfl,rfl⟩
    exact eq _ _ ⟨i,h hi,rfl,rfl⟩

/-- Each singleton must exceed its complement in a distinct coordinate. -/
theorem lower_bound [Fintype I] {d : ℕ} (stamp : Set I → Fin d → ℝ)
    (faithful : ∀ A B, (∀ k, stamp A k ≤ stamp B k) ↔ A ⊆ B) :
    Fintype.card I ≤ d := by
  have witness (i : I) : ∃ k, stamp {i}ᶜ k < stamp {i} k := by
    by_contra! h
    exact ((faithful {i} {i}ᶜ).mp h (Set.mem_singleton i)) (Set.mem_singleton i)
  choose f hf using witness
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have a := (faithful {i} {j}ᶜ).mpr (by simpa using Ne.symm ne) (f i)
    have b := (faithful {j} {i}ᶜ).mpr (by simpa using ne) (f i)
    have c := hf j
    rw [← eq] at c
    exact (not_lt_of_ge b) ((hf i).trans_le a |>.trans c)
  simpa using Fintype.card_le_of_injective f inj

theorem upper_bound (A B : Set I) :
    (∀ i, A.indicator (fun _ => (1:ℝ)) i ≤ B.indicator (fun _ => (1:ℝ)) i) ↔ A ⊆ B := by
  classical
  constructor
  · intro h i hi
    by_contra miss
    exact (not_le_of_gt (zero_lt_one : (0:ℝ) < 1)) (by simpa [hi,miss] using h i)
  · intro h i
    by_cases hi : i ∈ A
    · simp [hi,h hi]
    · by_cases hb : i ∈ B <;> simp [hi,hb]

def finite (E : Edges V) := Set.Finite {p : V × V | E p.1 p.2}

theorem star_finite [Fintype I] (e : Option I ↪ V) (A : Set I) : finite (star e A) := by
  apply (Set.finite_range (fun i : I => (e (some i),e none))).subset
  rintro ⟨a,b⟩ ⟨i,_,rfl,rfl⟩
  exact ⟨i,rfl⟩

theorem unbounded [Infinite V] (d : ℕ) (stamp : Edges V → Fin d → ℝ) :
    ¬ (∀ A B, finite A → finite B → ((∀ k, stamp A k ≤ stamp B k) ↔ recover G A B)) := by
  intro faithful
  let e : Option (Fin (d+1)) ↪ V :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding V))
  have b := lower_bound (fun S => stamp (star e S)) (fun A B =>
    (faithful _ _ (star_finite e A) (star_finite e B)).trans (star_order G e A B))
  simp at b

omit [Nontrivial G]

/-- The configuration is retained. The memory receives a group translation. -/
def write (i j : V) (x : V → G) (m : G) := m + (x i - x j)

variable {G} in
theorem undo (i j : V) (x : V → G) (m : G) :
    write G j i x (write G i j x m) = m := by unfold write; abel

variable {G} in
theorem commute (i j k l : V) (x : V → G) (m : G) :
    write G i j x (write G k l x m) = write G k l x (write G i j x m) := by
  unfold write
  abel

/-- If memory and phase inputs can be chosen independently, reading the final
register alone identifies every possible difference exactly iff at most one
initial offset is admissible. For an actual write require nonempty K. -/
theorem prepared (i j : V) (hne : i ≠ j) (K : Set G) :
    (∀ (x y : V → G) (m n : G), m ∈ K → n ∈ K →
      write G i j x m = write G i j y n → x i - x j = y i - y j) ↔ K.Subsingleton := by
  classical
  constructor
  · intro h m hm n hn
    let x := fun v => if v = i then n else (0 : G)
    let y := fun v => if v = i then m else (0 : G)
    have e : write G i j x m = write G i j y n := by simp [write,x,y,hne.symm,add_comm]
    simpa [x,y,hne.symm] using (h x y m n hm hn e).symm
  · intro hk x y m n hm hn eq
    unfold write at eq
    rw [hk hm hn] at eq
    exact add_left_cancel eq

end RecordOrder
#print axioms RecordOrder.path
#print axioms RecordOrder.component_shift
#print axioms RecordOrder.recover_iff
#print axioms RecordOrder.redundant
#print axioms RecordOrder.star_order
#print axioms RecordOrder.lower_bound
#print axioms RecordOrder.upper_bound
#print axioms RecordOrder.star_finite
#print axioms RecordOrder.unbounded
#print axioms RecordOrder.undo
#print axioms RecordOrder.commute
#print axioms RecordOrder.prepared
