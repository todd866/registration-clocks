import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A release measurement at the first visible change or a deadline

The prepared relation is a binary orientation. A visible change reverses
it and ends observation. A silent switch also reverses it, but keeps the
trial running. A hold leaves it alone. At the deadline the orientation is
read even if nothing was visible. Entries are population masses, not counts
claimed to be exact expectations in an empirical sample.
-/
noncomputable section
namespace Release

/-- A and B have already stopped at the first visible change, with the
orientation opposite to / the same as its preparation. C and D are still
running, opposite / same. At the deadline they become the timeout cells. -/
structure Cells where
  A : ℝ
  B : ℝ
  C : ℝ
  D : ℝ
  deriving Inhabited

def start : Cells := ⟨0,0,0,1⟩
def Cells.Valid (x : Cells) : Prop :=
  0 ≤ x.A ∧ 0 ≤ x.B ∧ 0 ≤ x.C ∧ 0 ≤ x.D ∧ x.A+x.B+x.C+x.D=1

/-- v and s denote probabilities of a visible change and a silent switch.
The rates may depend on orientation. Each source can be an aggregate
of subgroups with distinct histories and hazards. -/
structure Step where
  vSame : ℝ
  sSame : ℝ
  vOpp : ℝ
  sOpp : ℝ

def Step.Valid (e : Step) : Prop :=
  0 ≤ e.vSame ∧ 0 ≤ e.sSame ∧ e.vSame+e.sSame ≤ 1 ∧
  0 ≤ e.vOpp ∧ 0 ≤ e.sOpp ∧ e.vOpp+e.sOpp ≤ 1

def Step.Ratio (e : Step) (k : ℝ) : Prop :=
  e.sSame = k * e.vSame ∧ e.sOpp = k * e.vOpp

def advance (x : Cells) (e : Step) : Cells :=
  ⟨x.A + x.D*e.vSame, x.B + x.C*e.vOpp,
   x.C*(1-e.vOpp-e.sOpp) + x.D*e.sSame,
   x.D*(1-e.vSame-e.sSame) + x.C*e.sOpp⟩

def residual (k : ℝ) (x : Cells) := x.B+x.C-k*(x.A-x.B)

theorem start_valid : start.Valid := by norm_num [Cells.Valid, start]

theorem preserves (x : Cells) (e : Step) (hx : x.Valid) (he : e.Valid) :
    (advance x e).Valid := by
  obtain ⟨a,b,c,d,m⟩ := hx
  obtain ⟨v,s,t,w,u,z⟩ := he
  have i : 0 ≤ 1-e.vOpp-e.sOpp := by linarith
  have j : 0 ≤ 1-e.vSame-e.sSame := by linarith
  simp only [Cells.Valid, advance]
  exact ⟨add_nonneg a (mul_nonneg d v), add_nonneg b (mul_nonneg c w),
    add_nonneg (mul_nonneg c i) (mul_nonneg d s),
    add_nonneg (mul_nonneg d j) (mul_nonneg c u), by linarith⟩

/-- Exact drift when the hypothesized ratio is wrong. -/
theorem drift (k : ℝ) (x : Cells) (e : Step) :
    residual k (advance x e) = residual k x +
      x.D*(e.sSame-k*e.vSame) - x.C*(e.sOpp-k*e.vOpp) := by
  simp only [residual, advance]
  ring

theorem invariant (k : ℝ) (path : List Step)
    (h : ∀ e ∈ path, e.Ratio k) (x : Cells) :
    residual k (path.foldl advance x) = residual k x := by
  induction path generalizing x with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a,b⟩ := h e (by simp)
    rw [List.foldl_cons, ih (fun f hf => h f (by simp [hf])), drift, a, b]
    ring

/-- Population identification at any finite horizon. -/
theorem deadline (k : ℝ) (path : List Step)
    (h : ∀ e ∈ path, e.Valid ∧ e.Ratio k) :
    let x := path.foldl advance start
    x.Valid ∧ x.B+x.C = k*(x.A-x.B) := by
  have chain (xs : List Step) (hv : ∀ e ∈ xs, e.Valid) (x : Cells) (hx : x.Valid) :
      (xs.foldl advance x).Valid := by
    induction xs generalizing x with
    | nil => exact hx
    | cons e es ih =>
      exact ih (fun f hf => hv f (by simp [hf])) (advance x e)
        (preserves x e hx (hv e (by simp)))
  refine ⟨chain path (fun e he => (h e he).1) start start_valid, ?_⟩
  have H := invariant k path (fun e he => (h e he).2) start
  exact sub_eq_zero.mp (by simpa only [residual, start, sub_zero, add_zero, mul_zero] using H)

/-- Different cohorts, paths, ages or horizons can be pooled if the same
ratio holds within each. -/
theorem pool {ι : Type} (I : Finset ι) (x : ι → Cells) (w : ι → ℝ)
    (k : ℝ) (h : ∀ i ∈ I, residual k (x i) = 0) :
    (∑ i ∈ I, w i * ((x i).B + (x i).C)) =
      k * ∑ i ∈ I, w i * ((x i).A - (x i).B) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [sub_eq_zero.mp (h i hi : (x i).B+(x i).C-k*((x i).A-(x i).B)=0)]
  ring

theorem informative (x : Cells) (k : ℝ) (hk : 0 ≤ k) (hx : x.Valid)
    (hit : 0 < x.A+x.B) (h : x.B+x.C=k*(x.A-x.B)) :
    x.B < x.A := by
  obtain ⟨_,b,c,_,_⟩ := hx
  by_contra! he
  have hu := mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr he)
  linarith

theorem recover (x : Cells) (k : ℝ) (hk : 0 ≤ k) (hx : x.Valid)
    (hit : 0 < x.A+x.B) (h : x.B+x.C=k*(x.A-x.B)) :
    (x.B+x.C)/(x.A-x.B) = k :=
  (div_eq_iff (sub_pos.mpr (informative x k hk hx hit h)).ne').mpr h

/-- Omitting timeouts subtracts exactly C/(A-B). -/
theorem omission (x : Cells) (k : ℝ) (h : x.B+x.C=k*(x.A-x.B))
    (hit : x.B < x.A) : k - x.B/(x.A-x.B) = x.C/(x.A-x.B) := by
  rw [sub_eq_iff_eq_add, ← add_div, add_comm x.C, h, mul_div_cancel_right₀ _ (sub_pos.mpr hit).ne']

/-- With per-bin opportunity rate l, visibility probability p conditional
on an opportunity, and switch probability r conditional on a miss. -/
def mark (l p r : ℝ) : Step :=
  ⟨l*p,l*(1-p)*r,l*p,l*(1-p)*r⟩

theorem mark_ratio (l p r : ℝ) (hp : 0 < p) :
    (mark l p r).Ratio ((1-p)*r/p) := by
  simp only [Step.Ratio, mark]
  constructor <;> field_simp

/-- Even knowledge of the full transition step does not identify r
without additional information about p or the opportunity process. -/
theorem same_step : mark (1/2) (1/2) (1/2) = mark (3/4) (1/3) (1/4) := by
  norm_num [mark]

/-- At p=1/2 the fitted ratio is the silent switch probability. -/
theorem fair_test {x : Cells} {r : ℝ} (hr : r ≤ 1) (hba : x.B ≤ x.A)
    (h : x.B+x.C = r*(x.A-x.B)) : 2*x.B+x.C ≤ x.A := by
  linarith [mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hba)]

/-- Symmetric orientation misclassification, same error for hits and
timeouts. A known reliability can be calibrated away. -/
def readout (x : Cells) (ε : ℝ) : Cells :=
  ⟨(1-ε)*x.A+ε*x.B,(1-ε)*x.B+ε*x.A,
   (1-ε)*x.C+ε*x.D,(1-ε)*x.D+ε*x.C⟩

theorem error_correct (x : Cells) (ε k : ℝ) (hx : x.Valid)
    (h : x.B+x.C=k*(x.A-x.B)) :
    let y := readout x ε
    y.B+y.C-ε = k*(y.A-y.B) := by
  have hm := hx.2.2.2.2
  simp only [readout]
  linear_combination (1-2*ε)*h + ε*hm

/-- Any opportunity probability and both success probabilities in
the unit interval give a valid update. -/
theorem mark_valid {l p r : ℝ} (hl : l ∈ Set.Icc (0:ℝ) 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (mark l p r).Valid := by
  have hv := mul_nonneg hl.1 hp.1
  have hn := mul_nonneg hl.1 (sub_nonneg.mpr hp.2)
  have hs := mul_nonneg hn hr.1
  have hsum : l*p+l*(1-p)*r ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left hr.2 hn, hl.2]
  exact ⟨hv,hs,hsum,hv,hs,hsum⟩

/-- The two probabilities below are observable even with a noisy
orientation readout. X is a signed contrast, Y is a mismatch rate. -/
def X (x : Cells) := x.A-x.B
def Y (x : Cells) := x.B+x.C

theorem line (path : List Step) (k ε : ℝ)
    (h : ∀ e ∈ path, e.Valid ∧ e.Ratio k) :
    let y := readout (path.foldl advance start) ε
    Y y = ε + k * X y := by
  obtain ⟨hv,hb⟩ := deadline k path h
  have h' := error_correct _ ε k hv hb
  unfold Y X
  linarith

theorem two_deadlines {x y : Cells} {k ε : ℝ}
    (hx : Y x = ε+k*X x) (hy : Y y = ε+k*X y) (hne : X x ≠ X y) :
    (Y x-Y y)/(X x-X y) = k ∧
    Y x-((Y x-Y y)/(X x-X y))*X x = ε := by
  have h : (Y x-Y y)/(X x-X y) = k := by
    rw [div_eq_iff (sub_ne_zero.mpr hne), hx, hy]
    ring
  rw [h,hx]
  exact ⟨rfl,by ring⟩

theorem third_deadline {x y z : Cells} {k ε : ℝ}
    (hx : Y x = ε+k*X x) (hy : Y y = ε+k*X y) (hz : Y z = ε+k*X z) :
    (Y z-Y x)*(X y-X x) = (Y y-Y x)*(X z-X x) := by
  rw [hz,hx,hy]
  ring

/-- Stability given an explicit bound on each vertical residual.
The denominator is the separation in the MEASURED X coordinate. -/
theorem slope_error {x y : Cells} {k ε η : ℝ}
    (hx : |Y x-(ε+k*X x)| ≤ η) (hy : |Y y-(ε+k*X y)| ≤ η)
    (hne : X x ≠ X y) :
    |(Y x-Y y)/(X x-X y)-k| ≤ 2*η/|X x-X y| := by
  have h : (Y x-Y y)/(X x-X y)-k =
      ((Y x-(ε+k*X x))-(Y y-(ε+k*X y)))/(X x-X y) := by
    rw [div_sub' (sub_ne_zero.mpr hne)]
    ring
  rw [h, abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith

/-- A constructive counterexample. At fixed lag a probe which never
changes trivially reproduces the mean visible parity for *every* trace. -/
theorem frozen_score (I : Finset ℕ) (q visible : ℕ → ℝ) :
    (∑ i ∈ I, q i * (1 * visible i)) = ∑ i ∈ I, q i * visible i := by
  simp

/-- With a frozen response and a positive chance of a visible outcome,
the deadline equation cannot hold with nonnegative k. -/
theorem frozen_excluded (a k : ℝ) (ha : 0 < a) (hk : 0 ≤ k) :
    residual k ⟨0,a,0,1-a⟩ ≠ 0 := by
  simp only [residual]
  nlinarith

/-! ## How many distinguishable states must survive the common rhythm?

The preparation is uniform over n choices. All its influence on the
guess passes through one of m classical states. At release, p i s is the
probability of state s given preparation i, and g s i the probability
of guessing i from state s. A decoder may abstain. Only the necessary
one-sided bounds on these probabilities are used below.
-/

theorem success_budget {n m : ℕ}
    (p : Fin n → Fin m → ℝ) (g : Fin m → Fin n → ℝ)
    (hp : ∀ i s, p i s ≤ 1) (hg : ∀ s i, 0 ≤ g s i)
    (ht : ∀ s, ∑ i, g s i ≤ 1) :
    (∑ i, ∑ s, p i s * g s i) ≤ (m : ℝ) := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _s : Fin m, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro s _
      apply le_trans _ (ht s)
      exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (hg s i) (hp i s)
    _ = _ := by simp

/-- A population lower bound after accounting for any independently
bounded excess in success probability over the model prediction. -/
theorem states_needed {n m : ℕ} (acc err : ℝ)
    (p : Fin n → Fin m → ℝ) (g : Fin m → Fin n → ℝ)
    (hp : ∀ i s, p i s ≤ 1) (hg : ∀ s i, 0 ≤ g s i)
    (ht : ∀ s, ∑ i, g s i ≤ 1)
    (hfit : (n : ℝ) * acc ≤ (∑ i, ∑ s, p i s * g s i) + n * err) :
    (n : ℝ) * (acc - err) ≤ m := by
  linarith [success_budget p g hp hg ht]

/-- With a uniform positive floor on corrected accuracy over arbitrarily
large experiments, no single fixed finite state budget can suffice. -/
theorem no_uniform_budget (m : ℕ) (floor : ℝ) (h : 0 < floor) :
    ¬ ∀ n : ℕ, (n : ℝ) * floor ≤ m := by
  intro hb
  obtain ⟨n, hn⟩ := exists_nat_gt ((m : ℝ) / floor)
  exact (not_lt_of_ge (hb n)) ((div_lt_iff₀ h).mp hn)

/-- Allow a finite recorded trace x to be available to the decoder too.
w is joint mass of trace, preparation and memory. An upper bound u x
on each preparation's joint mass with trace x also bounds w x i s.
The sum of the tight trace-only bounds is optimal trace-only accuracy.
No independence between trace, memory and preparation is needed. -/
theorem record_budget {n m t : ℕ}
    (w : Fin t → Fin n → Fin m → ℝ) (u : Fin t → ℝ)
    (g : Fin t → Fin m → Fin n → ℝ)
    (hw : ∀ x i s, w x i s ≤ u x) (hu : ∀ x, 0 ≤ u x)
    (hg : ∀ x s i, 0 ≤ g x s i) (ht : ∀ x s, ∑ i, g x s i ≤ 1) :
    (∑ x, ∑ s, ∑ i, w x i s * g x s i) ≤ (m : ℝ) * ∑ x, u x := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  calc
    _ ≤ ∑ _s : Fin m, u x := by
      apply Finset.sum_le_sum
      intro s _
      calc
        _ ≤ ∑ i, u x * g x s i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw x i s) (hg x s i)
        _ ≤ u x := by
          rw [← Finset.mul_sum]
          exact mul_le_of_le_one_right (hu x) (ht x s)
    _ = _ := by simp

#print axioms record_budget
#print axioms success_budget
#print axioms states_needed
#print axioms no_uniform_budget
#print axioms mark_valid
#print axioms line
#print axioms two_deadlines
#print axioms third_deadline
#print axioms slope_error
#print axioms frozen_score
#print axioms frozen_excluded
#print axioms start_valid
#print axioms preserves
#print axioms drift
#print axioms invariant
#print axioms deadline
#print axioms pool
#print axioms informative
#print axioms recover
#print axioms omission
#print axioms mark_ratio
#print axioms same_step
#print axioms fair_test
#print axioms error_correct
end Release
