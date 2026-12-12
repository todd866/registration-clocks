import PrimeWindow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A state-dependent reversible oscillator model. The readout is local
to each pair. Finite cutoffs appear only in the analysis of its support. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace BeatClock

abbrev State := ℕ → ℝ

def flow (ω : State) (t : ℝ) (x : State) : State := fun j => x j + ω j*t

theorem flow_add (ω x : State) (s t : ℝ) :
    flow ω t (flow ω s x) = flow ω (s+t) x := by ext; simp [flow]; ring

theorem inverse (ω x : State) (t : ℝ) : flow ω (-t) (flow ω t x) = x := by
  rw [flow_add, add_neg_cancel]
  ext; simp [flow]

def gate (a : ℝ) := (1+cos a)/2

/-- Smooth phases, continuous local response. Full overlap product when
cosine similarity is at most -1/4, idle when it is nonnegative. -/
def response (a b : ℝ) := max (gate a * gate b) (min 1 (1+4*cos (b-a)))

theorem gate_range (a : ℝ) : 0 ≤ gate a ∧ gate a ≤ 1 := by
  unfold gate
  constructor <;> linarith [neg_one_le_cos a, cos_le_one a]

theorem response_range (a b : ℝ) : 0 ≤ response a b ∧ response a b ≤ 1 := by
  unfold response
  exact ⟨(mul_nonneg (gate_range a).1 (gate_range b).1).trans (le_max_left _ _),
    max_le ((mul_le_of_le_one_left (gate_range b).1 (gate_range a).2).trans (gate_range b).2) (min_le_left _ _)⟩

theorem idle {a b : ℝ} (h : 0 ≤ cos (b-a)) : response a b = 1 :=
  le_antisymm (response_range a b).2 ((le_min le_rfl (by linarith)).trans (le_max_right _ _))

theorem full {a b : ℝ} (h : cos (b-a) ≤ -1/4) :
    response a b = gate a * gate b := by
  unfold response
  exact max_eq_left ((min_le_right _ _).trans
    ((show 1+4*cos (b-a) ≤ 0 by linarith).trans (mul_nonneg (gate_range a).1 (gate_range b).1)))

theorem suppressed {a b : ℝ} (h : cos (b-a) ≤ -1/4) :
    response a b ≤ 3/4 := by
  rw [full h]
  have hc := cos_le_one (b+a)
  rw [cos_add] at hc
  rw [cos_sub] at h
  have hs : (cos a + cos b)^2 ≤ 2 := by
    nlinarith [sin_sq_add_cos_sq a, sin_sq_add_cos_sq b, sq_nonneg (sin a + sin b)]
  have ht : cos a + cos b ≤ 3/2 := by nlinarith
  unfold gate
  nlinarith

def gap (x : State) (i : ℕ) := x (2*i+1) - x (2*i)

structure Band (ω x : State) : Prop where
  initial : ∀ i, |gap x i| ≤ π/8
  lower : ∀ i : ℕ, 9*π ≤ (i+8:ℝ)*gap ω i
  upper : ∀ i : ℕ, (i+8:ℝ)*gap ω i ≤ 10*π

def pair (x : State) (i : ℕ) := response (x (2*i)) (x (2*i+1))
def read (N : ℕ) (x : State) := ∏ i ∈ Finset.range N, pair x i

theorem gap_flow (ω x : State) (t : ℝ) (i : ℕ) :
    gap (flow ω t x) i = gap x i + gap ω i * t := by
  unfold gap flow
  ring

theorem cos_band {y : ℝ} (hl : 5*π/8 ≤ y) (hu : y ≤ 11*π/8) :
    cos y ≤ -1/4 := by
  have h := le_sin_mul (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have hz : π/8 ≤ y-π/2 := by linarith
  have hw : π/8 ≤ 3*π/2-y := by linarith
  rw [show π/2*(1/4) = π/8 by ring] at h
  rcases le_total y π with hy|hy
  · have hi := h.trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) hz)
    rw [sin_sub, cos_pi_div_two, sin_pi_div_two] at hi
    linarith
  · have hi := h.trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) hw)
    rw [show 3*π/2-y = π-(y-π/2) by ring, sin_pi_sub, sin_sub, cos_pi_div_two, sin_pi_div_two] at hi
    linarith

variable {ω x : State}

theorem moving_band (h : Band ω x) (i : ℕ) (t : ℝ)
    (lo : 8*t ≤ (i:ℝ)+8) (hi : (i:ℝ)+8 ≤ 12*t) :
    cos (gap (flow ω t x) i) ≤ -1/4 := by
  have ht : 0 ≤ t := by linarith [(Nat.cast_nonneg (α := ℝ) i)]
  have hp : 0 < (i:ℝ)+8 := by positivity
  have hl : 3*π/4 ≤ gap ω i * t := by
    apply le_of_mul_le_mul_left _ hp
    linarith [mul_le_mul_of_nonneg_right (h.lower i) ht, mul_le_mul_of_nonneg_right hi pi_pos.le]
  have hu : gap ω i * t ≤ 5*π/4 := by
    apply le_of_mul_le_mul_left _ hp
    linarith [mul_le_mul_of_nonneg_right (h.upper i) ht, mul_le_mul_of_nonneg_right lo pi_pos.le]
  rw [gap_flow]
  exact cos_band (by linarith [(abs_le.mp (h.initial i)).1]) (by linarith [(abs_le.mp (h.initial i)).2])

theorem inactive (h : Band ω x) (i : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hi : 32*t ≤ (i:ℝ)+8) : pair (flow ω t x) i = 1 := by
  have hp : 0 < (i:ℝ)+8 := by positivity
  have hl : 0 ≤ gap ω i := nonneg_of_mul_nonneg_right (by linarith [h.lower i, pi_pos]) hp
  have hu : gap ω i * t ≤ 5*π/16 := by
    apply le_of_mul_le_mul_left _ hp
    linarith [mul_le_mul_of_nonneg_right (h.upper i) ht, mul_le_mul_of_nonneg_right hi pi_pos.le]
  apply idle
  change 0 ≤ cos (gap (flow ω t x) i)
  rw [gap_flow]
  exact (cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp (h.initial i)).1, mul_nonneg hl ht, pi_pos],
    by linarith [(abs_le.mp (h.initial i)).2, pi_pos]⟩).le

/-- The rate depends only on the state. No truncation or time-dependent index is an input. -/
def rate (y : State) := ⨅ N : ℕ, read N y

theorem read_nonneg (y : State) (N : ℕ) : 0 ≤ read N y :=
  Finset.prod_nonneg fun _ _ => (response_range _ _).1

theorem rate_le (y : State) (N : ℕ) : rate y ≤ read N y :=
  ciInf_le (show BddBelow (Set.range (fun n => read n y)) from
    ⟨0, by rintro _ ⟨n,rfl⟩; exact read_nonneg y n⟩) N

theorem rate_eq (h : Band ω x) {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hn : 32*t ≤ N) :
    rate (flow ω t x) = read N (flow ω t x) := by
  refine le_antisymm (rate_le _ _) (le_ciInf fun k => ?_)
  unfold read
  rcases le_total N k with hk|hk
  · refine le_of_eq (Finset.prod_subset (Finset.range_mono hk) ?_)
    intro i _ hi
    have hni := Nat.le_of_not_lt (fun hl => hi (Finset.mem_range.mpr hl))
    exact inactive h i ht (by linarith [show (N:ℝ) ≤ i by exact_mod_cast hni])
  · exact Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.range_mono hk)
      (fun _ _ => (response_range _ _).1) (fun _ _ _ => (response_range _ _).2)

theorem start (h : Band ω x) : rate x = 1 := by
  have eq := rate_eq h (le_refl (0:ℝ)) (N := 0) (by simp)
  have h0 : flow ω 0 x = x := by ext i; simp [flow]
  rw [h0,read,Finset.range_zero,Finset.prod_empty] at eq
  exact eq

theorem block (h : Band ω x) (m : ℕ) {t : ℝ} (ht : t ∈ Icc ((m:ℝ)+2) (m+3)) :
    rate (flow ω t x) ≤ (3/4:ℝ)^(4*m) := by
  let I := Finset.Ico (8*m+16) (12*m+16)
  have hc : I.card = 4*m := by unfold I; rw [Nat.card_Ico]; omega
  have sub : I ⊆ Finset.range (12*m+16) :=
    fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  refine (rate_le _ (12*m+16)).trans ?_
  unfold read
  refine (Finset.prod_le_prod_of_subset_of_le_one₀ sub (fun _ _ => (response_range _ _).1)
    (fun _ _ _ => (response_range _ _).2)).trans ?_
  rw [← hc, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => (response_range _ _).1) ?_
  intro i hi
  obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hi
  have l : 8*(m:ℝ)+16 ≤ i := by exact_mod_cast lo
  have u : (i:ℝ) < 12*m+16 := by exact_mod_cast up
  exact suppressed (moving_band h i t (by linarith [ht.2]) (by linarith [ht.1]))

theorem envelope (h : Band ω x) (t : ℝ) :
    rate (flow ω t x) ≤ exp (3-t) := by
  by_cases ht : t < 2
  · have h0 := rate_le (flow ω t x) 0
    simp only [read, Finset.range_zero, Finset.prod_empty] at h0
    exact h0.trans (one_le_exp_iff.mpr (by linarith))
  let n := ⌊t-2⌋₊
  have l : (n:ℝ) ≤ t-2 := Nat.floor_le (by linarith)
  have u : t-2 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  refine (block h n ⟨by linarith,by linarith⟩).trans ?_
  have hq : (3:ℝ)/4 ≤ exp (-1/4) := by linarith [add_one_le_exp (-1/4)]
  refine (pow_le_pow_left₀ (by norm_num) hq (4*n)).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  push_cast
  linarith

end BeatClock

#print axioms BeatClock.flow_add
#print axioms BeatClock.inverse
#print axioms BeatClock.gate_range
#print axioms BeatClock.response_range
#print axioms BeatClock.idle
#print axioms BeatClock.full
#print axioms BeatClock.suppressed
#print axioms BeatClock.gap_flow
#print axioms BeatClock.cos_band
#print axioms BeatClock.moving_band
#print axioms BeatClock.inactive
#print axioms BeatClock.read_nonneg
#print axioms BeatClock.rate_le
#print axioms BeatClock.rate_eq
#print axioms BeatClock.start
#print axioms BeatClock.block
#print axioms BeatClock.envelope
