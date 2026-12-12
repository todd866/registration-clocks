import WindowDensity

/-! A matching schedule on a single window. Activate only aligned gates until
a switching time. Use pairs of additional nearly equal frequencies with
opposite phases afterwards. The phases are fixed throughout. -/
noncomputable section
open Real Set MeasureTheory
namespace PrimeWindow

def aligned (w : ℕ → ℝ) (d : ℕ) (x : ℝ) :=
  ∏ i ∈ Finset.range d, sin (w i*x)^2

def pairs (u v : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  ∏ i ∈ Finset.range n, cos (u i*x)^2 * sin (v i*x)^2

theorem pair_bound {a b : ℝ} (h : |b-a| ≤ 1/5) :
    cos a ^ 2 * sin b ^ 2 ≤ 9/25 := by
  have hh := abs_le.mp ((abs_sin_le_abs (x := b-a)).trans h)
  have hl := abs_le.mp (abs_sin_le_one (b+a))
  rw [sin_sub] at hh
  rw [sin_add] at hl
  have hp : -3/5 ≤ cos a * sin b := by linarith
  have hq : cos a * sin b ≤ 3/5 := by linarith
  rw [← mul_pow]
  nlinarith

theorem pairs_bound (u v : ℕ → ℝ) (n : ℕ) {x : ℝ}
    (h : ∀ i ∈ Finset.range n, |v i*x-u i*x| ≤ 1/5) :
    pairs u v n x ≤ (9/25 : ℝ)^n := by
  unfold pairs
  have hh := Finset.prod_le_prod₀ (s := Finset.range n)
    (fun i _ => mul_nonneg (sq_nonneg (cos (u i*x))) (sq_nonneg (sin (v i*x))))
    (fun i hi => pair_bound (h i hi))
  simpa only [Finset.prod_const, Finset.card_range] using hh

theorem aligned_bound (w : ℕ → ℝ) (d : ℕ) {x h : ℝ} (hx : x ∈ Icc 0 h) :
    aligned w d x ≤ (∏ i ∈ Finset.range d, (w i)^2) * (h^2)^d := by
  unfold aligned
  have hi (i : ℕ) : sin (w i*x)^2 ≤ (w i)^2*h^2 := by
    refine sin_sq_le_sq.trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith [hx.1, hx.2]) (sq_nonneg _)
  have hh := Finset.prod_le_prod₀ (s := Finset.range d)
    (fun i _ => sq_nonneg (sin (w i*x))) (fun i _ => hi i)
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] using hh

/-- The target M is an integrated increment. Conditions pay half of M for
each piece at the initial cut h. If the all-aligned window gives enough
progress, some later cut hits M exactly. -/
theorem exact_switch (w u v : ℕ → ℝ) (d n : ℕ) {P h M : ℝ}
    (hh : 0 ≤ h) (hp : h ≤ P)
    (phase : ∀ x ∈ Icc h P, ∀ i ∈ Finset.range n, |v i*x-u i*x| ≤ 1/5)
    (early : (∏ i ∈ Finset.range d, (w i)^2) * h^(2*d+1) ≤ M/2)
    (late : P * (9/25)^n ≤ M/2)
    (reachable : M ≤ ∫ x in (0:ℝ)..P, aligned w d x) :
    ∃ t ∈ Icc h P, (∫ x in (0:ℝ)..t, aligned w d x) +
      (∫ x in t..P, pairs u v n x) = M := by
  have ha : Continuous (aligned w d) := by unfold aligned; fun_prop
  have hb : Continuous (pairs u v n) := by unfold pairs; fun_prop
  have lo := intervalIntegral.integral_mono_on (μ := volume) hh (ha.intervalIntegrable 0 h)
    intervalIntegrable_const (fun x hx => aligned_bound w d hx)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at lo
  have hi := intervalIntegral.integral_mono_on (μ := volume) hp (hb.intervalIntegrable h P)
    intervalIntegrable_const (fun x hx => pairs_bound u v n (phase x hx))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  rw [pow_succ, pow_mul] at early
  let f := fun t : ℝ => (∫ x in (0:ℝ)..t, aligned w d x) -
    (∫ x in P..t, pairs u v n x)
  have hc : Continuous f := (intervalIntegral.continuous_primitive
    (fun a b => ha.intervalIntegrable a b) 0).sub
      (intervalIntegral.continuous_primitive (fun a b => hb.intervalIntegrable a b) P)
  have hl : f h ≤ M := by
    unfold f
    rw [intervalIntegral.integral_symm h P]
    linarith [mul_nonneg hh (by positivity : (0:ℝ) ≤ (9/25)^n)]
  have hr : M ≤ f P := by simpa [f] using reachable
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hp hc.continuousOn (show M ∈ Icc (f h) (f P) from ⟨hl,hr⟩)
  refine ⟨t,ht,?_⟩
  rw [intervalIntegral.integral_symm P t, ← sub_eq_add_neg]
  exact he


/-- For exponentially shrinking cycle increments and sufficiently slow pool
growth, the total motion spent at or below a fixed count is finite. -/
theorem finite_low_time (w b : ℕ → ℝ) (A : ℝ → Finset ℕ) (U : ℕ → Finset ℕ)
    {D P C r : ℝ} (hD : 0 ≤ D) (hP : 0 < P) (hr : r < P/(2*D+1))
    (hw : ∀ i, 0 < w i)
    (hA : ∀ n : ℕ, ∀ x ∈ Icc (n*P) (n*P+P), A x ⊆ U n)
    (size : ∀ n : ℕ, P+poolTime w (U n) P * log 4 ≤ C * exp (n*r))
    (hf : ∀ n : ℕ, IntervalIntegrable (fun x => value w b (A x) x) volume (n*P) (n*P+P))
    (mass : ∀ n : ℕ, (∫ x in n*P..n*P+P, value w b (A x) x) ≤ P * exp (-(n*P)))
    (hi : ∀ n : ℕ, IntervalIntegrable (low A D) volume (n*P) (n*P+P)) :
    Summable (fun n : ℕ => ∫ x in n*P..n*P+P, low A D x) := by
  refine Summable.of_nonneg_of_le (fun n =>
    intervalIntegral.integral_nonneg (by linarith) (fun x _ => by unfold low; split <;> norm_num))
    ?_ ((summable_geometric_of_lt_one (exp_pos (r-P/(2*D+1))).le
      (exp_lt_one_iff.mpr (by linarith))).mul_left C)
  intro n
  have h := low_time w b (U n) hP (fun i _ => hw i) A (hA n) (hf n) (mass n)
    hD (by positivity) (hi n)
  refine (h.trans (mul_le_mul_of_nonneg_right (size n) (exp_pos _).le)).trans ?_
  rw [mul_assoc, ← exp_add, ← exp_nat_mul]
  exact le_of_eq (by ring_nf)

end PrimeWindow

#print axioms PrimeWindow.pair_bound
#print axioms PrimeWindow.pairs_bound
#print axioms PrimeWindow.aligned_bound
#print axioms PrimeWindow.exact_switch

#print axioms PrimeWindow.finite_low_time
