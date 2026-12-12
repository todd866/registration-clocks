import BeatLimit

noncomputable section
open Real Set MeasureTheory
namespace BeatClock
variable {ω x : State}
theorem strong_pair {a b : ℝ} (h : cos (b-a) ≤ -1/4) :
    response a b ≤ 2/3 := by
  rw [full h]
  have hc := cos_le_one (b+a)
  rw [cos_add] at hc
  rw [cos_sub] at h
  have hs : (cos a + cos b)^2 ≤ 3/2 := by
    nlinarith [sin_sq_add_cos_sq a, sin_sq_add_cos_sq b, sq_nonneg (sin a + sin b)]
  have ht : cos a + cos b ≤ 5/4 := by nlinarith
  unfold gate
  nlinarith

theorem count_bound (h : Band ω x) (k d : ℕ) (t : ℝ)
    (band : ∀ i ∈ Finset.Ico k (k+d), 8*t ≤ (i:ℝ)+8 ∧ (i:ℝ)+8 ≤ 12*t) :
    rate (flow ω t x) ≤ (2/3:ℝ)^d := by
  let I := Finset.Ico k (k+d)
  have hc : I.card = d := by unfold I; rw [Nat.card_Ico]; omega
  have sub : I ⊆ Finset.range (k+d) :=
    fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  refine (rate_le _ (k+d)).trans ?_
  unfold read
  refine (Finset.prod_le_prod_of_subset_of_le_one₀ sub (fun _ _ => (response_range _ _).1)
    (fun _ _ _ => (response_range _ _).2)).trans ?_
  rw [← hc, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => (response_range _ _).1) ?_
  intro i hi
  exact strong_pair (moving_band h i t (band i hi).1 (band i hi).2)

def area (ω x : State) (T : ℝ) := ∫ t in (0:ℝ)..T, rate (flow ω t x)

theorem increment (h : Band ω x) {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (bound : ∀ t ∈ Icc a b, rate (flow ω t x) ≤ c) :
    area ω x b ≤ area ω x a + (b-a)*c := by
  obtain ⟨N,hN⟩ := exists_nat_gt (32*b)
  unfold area
  rw [finite_agreement h (ha.trans hab) hN.le,
    finite_agreement h ha (by linarith : 32*a ≤ N)]
  have hi := (continuous_read ω x N).intervalIntegrable (μ := volume)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b)]
  apply add_le_add_right
  have v := intervalIntegral.integral_mono_on hab (hi a b)
    (intervalIntegrable_const (c := c)) (fun t ht => by
      rw [← rate_eq h (ha.trans ht.1) (by linarith [ht.2] : 32*t ≤ N)]
      exact bound t ht)
  simpa using v

theorem early (h : Band ω x) (n : ℕ) (hn : n ≤ 4) :
    area ω x ((8+n:ℝ)/12) ≤ 2/3+1/6*(1-(2/3:ℝ)^n) := by
  induction n with
  | zero =>
    have v := increment h (a := 0) (b := 8/12) (c := 1) le_rfl (by norm_num)
      (fun t _ => by simpa [read] using rate_le (flow ω t x) 0)
    norm_num [area] at v ⊢
    exact v
  | succ n ih =>
    have hn' : (n:ℝ)+1 ≤ 4 := by exact_mod_cast hn
    push_cast
    have v := increment h (a := (8+n:ℝ)/12) (b := (8+(n+1):ℝ)/12)
      (c := (2/3:ℝ)^(n+1)) (by positivity) (by linarith) (fun t ht => by
        apply count_bound h 0 (n+1)
        intro i hi
        have le : i ≤ n := by have := (Finset.mem_Ico.mp hi).2; omega
        constructor
        · linarith [ht.2, Nat.cast_nonneg (α := ℝ) i]
        · linarith [ht.1, show (i:ℝ) ≤ n by exact_mod_cast le])
    rw [pow_succ] at v ⊢
    linarith [ih (by omega)]

theorem late (h : Band ω x) (n : ℕ) :
    area ω x (1+(n:ℝ)/4) ≤ 5/6+4/27*(1-(2/3:ℝ)^n) := by
  induction n with
  | zero =>
    have v := early h 4 le_rfl
    norm_num at v ⊢
    linarith
  | succ n ih =>
    push_cast
    have v := increment h (a := 1+(n:ℝ)/4) (b := 1+(n+1:ℝ)/4)
      (c := (2/3:ℝ)^(n+4)) (by positivity) (by linarith) (fun t ht => by
        have hl : 8 ≤ 8*t := by linarith [ht.1,Nat.cast_nonneg (α := ℝ) n]
        have hf : 8 ≤ ⌊8*t⌋₊ := Nat.le_floor (by norm_num; linarith)
        apply count_bound h (⌊8*t⌋₊-7) (n+4)
        intro i hi
        obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hi
        have a : ⌊8*t⌋₊+1 ≤ i+8 := by omega
        have b : i+8 ≤ ⌊8*t⌋₊+4+n := by omega
        have al : (⌊8*t⌋₊:ℝ)+1 ≤ (i:ℝ)+8 := by exact_mod_cast a
        have bl : (i:ℝ)+8 ≤ (⌊8*t⌋₊:ℝ)+4+n := by exact_mod_cast b
        constructor
        · linarith [Nat.lt_floor_add_one (8*t)]
        · linarith [ht.1, Nat.floor_le (by linarith : 0 ≤ 8*t)])
    rw [pow_add] at v
    rw [pow_succ]
    linarith

theorem subunit (h : Band ω x) {T : ℝ} (ht : 0 ≤ T) :
    area ω x T ≤ 53/54 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (4*T)
  let b := 1+(n:ℝ)/4
  have hb : T ≤ b := by unfold b; linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (32*b)
  have v : area ω x T ≤ area ω x b := by
    unfold area
    rw [finite_agreement h ht (by linarith : 32*T ≤ N), finite_agreement h (ht.trans hb) hN.le]
    have hi := (continuous_read ω x N).intervalIntegrable (μ := volume)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi T b)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hb (fun t _ => read_nonneg _ _))
  exact v.trans ((late h n).trans (by linarith [show 0 ≤ (2/3:ℝ)^n by positivity]))
end BeatClock
#print axioms BeatClock.strong_pair
#print axioms BeatClock.count_bound
#print axioms BeatClock.increment
#print axioms BeatClock.early
#print axioms BeatClock.late
#print axioms BeatClock.subunit
