import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel construction — Poudel, Sailza & Grigolini (2026)

`Meditation-induced coherence and perennial aging`, Front. Netw. Physiol. (2026),
DOI 10.3389/fnetp.2026.1948000.

Lean 4.36.0 + Mathlib `v4.36.0`.
The Adler slip period is checked through the algebraic
identity `T² (ν² − K²) = (2π)²`; the quadrature is checked in Rust.
-/

namespace Grigolini2026

/-! ## C1. The μ = 2 boundary

`ψ(k) ∝ k^{−μ}` on the positive integers. The general term of the first moment
is `k · k^{−μ} = k^{1−μ}` for `k ≥ 1`, and Mathlib's `Real.summable_nat_rpow`
says `∑ k^p` converges iff `p < -1`. The `k = 0` summand is Mathlib's
convention for `0 ^ p` and does not move the threshold. -/

/-- For every positive integer, `k · k^{−μ} = k^{1−μ}`. -/
theorem waiting_term_eq (μ : ℝ) {k : ℕ} (hk : 0 < k) :
    (k : ℝ) * (k : ℝ) ^ (-μ) = (k : ℝ) ^ (1 - μ) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hexp : -μ + 1 = 1 - μ := by ring
  calc
    (k : ℝ) * (k : ℝ) ^ (-μ) = (k : ℝ) ^ (-μ) * (k : ℝ) := by ring
    _ = (k : ℝ) ^ (-μ + 1) := by rw [← Real.rpow_add_one hk0 (-μ)]
    _ = (k : ℝ) ^ (1 - μ) := by rw [hexp]

/-- For every positive integer, `k² · k^{−μ} = k^{2−μ}`. -/
theorem second_moment_term (μ : ℝ) {k : ℕ} (hk : 0 < k) :
    (k : ℝ) ^ 2 * (k : ℝ) ^ (-μ) = (k : ℝ) ^ (2 - μ) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hexp : (2 : ℝ) + (-μ) = 2 - μ := by ring
  calc
    (k : ℝ) ^ 2 * (k : ℝ) ^ (-μ)
        = (k : ℝ) ^ (2 : ℝ) * (k : ℝ) ^ (-μ) := by rw [Real.rpow_two]
    _ = (k : ℝ) ^ ((2 : ℝ) + -μ) := by rw [← Real.rpow_add hkpos]
    _ = (k : ℝ) ^ (2 - μ) := by rw [hexp]

/-- The mass `∑ k^{−μ}` converges iff `μ > 1` (the weights define a probability). -/
theorem summable_discrete_mass_iff (μ : ℝ) :
    Summable (fun k : ℕ => (k : ℝ) ^ (-μ)) ↔ 1 < μ := by
  rw [Real.summable_nat_rpow]
  constructor <;> intro h <;> linarith

/-- `∑ k · k^{−μ}` converges iff `μ > 2`. This is the finite-mean threshold. -/
theorem summable_discrete_mean_iff (μ : ℝ) :
    Summable (fun k : ℕ => (k : ℝ) ^ (1 - μ)) ↔ 2 < μ := by
  rw [Real.summable_nat_rpow]
  constructor <;> intro h <;> linarith

/-- `∑ k² · k^{−μ}` converges iff `μ > 3`. This is the finite-second-moment threshold. -/
theorem summable_discrete_second_moment_iff (μ : ℝ) :
    Summable (fun k : ℕ => (k : ℝ) ^ (2 - μ)) ↔ 3 < μ := by
  rw [Real.summable_nat_rpow]
  constructor <;> intro h <;> linarith

/-- The three thresholds together, with the term identifications for `k ≥ 1`. -/
theorem mu_boundary (μ : ℝ) :
    (∀ k : ℕ, 0 < k → (k : ℝ) * (k : ℝ) ^ (-μ) = (k : ℝ) ^ (1 - μ)) ∧
    (∀ k : ℕ, 0 < k → (k : ℝ) ^ 2 * (k : ℝ) ^ (-μ) = (k : ℝ) ^ (2 - μ)) ∧
    (Summable (fun k : ℕ => (k : ℝ) ^ (-μ)) ↔ 1 < μ) ∧
    (Summable (fun k : ℕ => (k : ℝ) ^ (1 - μ)) ↔ 2 < μ) ∧
    (Summable (fun k : ℕ => (k : ℝ) ^ (2 - μ)) ↔ 3 < μ) :=
  ⟨fun _ hk => waiting_term_eq μ hk, fun _ hk => second_moment_term μ hk,
    summable_discrete_mass_iff μ, summable_discrete_mean_iff μ,
    summable_discrete_second_moment_iff μ⟩

/-- Finite second moment (`μ > 3`) implies finite mean (`μ > 2`). -/
theorem second_moment_implies_mean {μ : ℝ} (h : 3 < μ) : 2 < μ := by linarith

/-! ## C2. The δ–μ relations, as exact rational arithmetic

Rule 3 of the paper: `δ = μ − 1` for `1 < μ < 2`, and `δ = 1/(μ − 1)` for `2 < μ < 3`.
The two branches meet at `μ = 2`, where `δ = 1`. -/

theorem delta_branches_meet :
    ((2 : ℚ) - 1 = 1) ∧ (1 / ((2 : ℚ) - 1) = 1) := by norm_num

/-- Naam Jap MDEA values `δ = 0.83, 0.76, 0.86` are `μ = 1.83, 1.76, 1.86`. -/
theorem naam_jap_mu_from_delta :
    ((83 : ℚ) / 100 + 1 = 183 / 100) ∧
    ((76 : ℚ) / 100 + 1 = 176 / 100) ∧
    ((86 : ℚ) / 100 + 1 = 186 / 100) := by norm_num

/-- Chi waiting-time indices `μ = 2.29, 2.59` are `δ = 100/129, 100/159`. -/
theorem chi_delta_from_mu :
    (1 / ((229 : ℚ) / 100 - 1) = 100 / 129) ∧
    (1 / ((259 : ℚ) / 100 - 1) = 100 / 159) := by norm_num

/-- `100/129 ≈ 0.775` sits in `(0.77, 0.78)` and `100/159 ≈ 0.629` sits in `(0.62, 0.63)`. -/
theorem chi_delta_two_decimals :
    (((77 : ℚ) / 100 < (100 : ℚ) / 129) ∧ ((100 : ℚ) / 129 < (78 : ℚ) / 100)) ∧
    (((62 : ℚ) / 100 < (100 : ℚ) / 159) ∧ ((100 : ℚ) / 159 < (63 : ℚ) / 100)) := by
  norm_num

/-! ## C3. Estimator identity

Under Rule 3, `μ = 1 + δ`, the spectrum exponent `β = 3 − μ`, and the regression
exponent `μ_R = 2 − δ` are linked algebraically through `δ`. DFA with `H = (4 − μ) / 2`
satisfies `2H − 1 = β` identically. -/

theorem muR_eq_beta (δ : ℝ) : 2 - δ = 3 - (1 + δ) := by ring

theorem two_H_minus_one_eq_beta (μ : ℝ) :
    2 * ((4 - μ) / 2) - 1 = 3 - μ := by ring

/-- Subject 8, before meditation. MDEA and Welch give `μ = 1.83`.
DFA `H = 1.08` gives `μ = 1.84` and `2H − 1 = 1.16`, one hundredth under `β = 1.17`.
The survival fit `μ = 1.84` differs from `1.83` by the same hundredth. -/
theorem subject8_before :
    ((83 : ℚ) / 100 + 1 = 183 / 100) ∧
    ((3 : ℚ) - 117 / 100 = 183 / 100) ∧
    ((2 : ℚ) - 83 / 100 = 117 / 100) ∧
    ((4 : ℚ) - 2 * (108 / 100) = 184 / 100) ∧
    (2 * ((108 : ℚ) / 100) - 1 = 116 / 100) ∧
    ((117 : ℚ) / 100 - 116 / 100 = 1 / 100) ∧
    ((184 : ℚ) / 100 - 183 / 100 = 1 / 100) := by norm_num

/-- During and after, `2H − 1` equals `3 − μ` from the MDEA `δ` with no remainder. -/
theorem subject8_during_after :
    (2 * ((112 : ℚ) / 100) - 1 = (3 : ℚ) - (76 / 100 + 1)) ∧
    ((4 : ℚ) - 2 * (112 / 100) = 76 / 100 + 1) ∧
    (2 * ((107 : ℚ) / 100) - 1 = (3 : ℚ) - (86 / 100 + 1)) ∧
    ((4 : ℚ) - 2 * (107 / 100) = 86 / 100 + 1) := by norm_num

/-! ## C4. Manneville exponent

`μ = 1 + 1/(z − 1) = z/(z − 1)`.
`z = 2` gives `μ = 2`; `z = 9/4` gives `μ = 9/5`; `z = 3` gives `μ = 3/2`. -/

theorem manneville_mu_identity (z : ℚ) (hz : z ≠ 1) :
    (1 : ℚ) + 1 / (z - 1) = z / (z - 1) := by
  have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  field_simp [hne]
  ring

theorem mu_of_z_two : (2 : ℚ) / (2 - 1) = 2 := by norm_num

theorem mu_of_z_nine_quarters : ((9 : ℚ) / 4) / (9 / 4 - 1) = 9 / 5 := by norm_num

theorem mu_of_z_three : (3 : ℚ) / (3 - 1) = 3 / 2 := by norm_num

theorem z_of_mu (μ : ℚ) (h : μ ≠ 1) :
    μ / (μ - 1) = 1 + 1 / (μ - 1) := by
  have hne : μ - 1 ≠ 0 := sub_ne_zero.mpr h
  field_simp [hne]
  ring

/-- Inverting the printed indices: `1.84 ↦ 46/21`, `1.76 ↦ 44/19`, `1.83 ↦ 183/83`. -/
theorem z_from_reported_mu :
    (((184 : ℚ) / 100) / (184 / 100 - 1) = 46 / 21) ∧
    (((176 : ℚ) / 100) / (176 / 100 - 1) = 44 / 19) ∧
    (((183 : ℚ) / 100) / (183 / 100 - 1) = 183 / 83) := by norm_num

/-- Grid check. `z = 9/4` lies between the `z` values of `μ = 1.83` and `μ = 1.76`,
and `μ = 9/5` lies between those two indices. -/
theorem nine_quarters_sits_between :
    (((183 : ℚ) / 83 < 9 / 4) ∧ ((9 : ℚ) / 4 < 44 / 19)) ∧
    (((176 : ℚ) / 100 < 9 / 5) ∧ ((9 : ℚ) / 5 < 183 / 100)) := by norm_num

/-! ## C7. Adler linearisation

`dφ/dt = ν − K sin φ`. A fixed point exists iff `|ν| ≤ K`. At the stable point
`φ* = arcsin(ν/K)` the derivative equals `−√(K² − ν²)`, so the recovery time
is `1/√(K² − ν²) = 1/√((K − ν)(K + ν))`. Above the edge the slip period `T`
satisfies `T² (ν² − K²) = (2π)²`. -/

theorem radicand_factor (K ν : ℝ) : K ^ 2 - ν ^ 2 = (K - ν) * (K + ν) := by ring

theorem adler_fixed_point_iff (K ν : ℝ) (hK : 0 < K) :
    (∃ φ : ℝ, ν - K * Real.sin φ = 0) ↔ |ν| ≤ K := by
  constructor
  · rintro ⟨φ, h⟩
    have hsin : ν = K * Real.sin φ := by linarith
    have habs : |Real.sin φ| ≤ 1 := Real.abs_sin_le_one φ
    rw [hsin, abs_mul, abs_of_pos hK]
    exact mul_le_of_le_one_right hK.le habs
  · intro h
    refine ⟨Real.arcsin (ν / K), ?_⟩
    have h1 : -1 ≤ ν / K := by
      rw [le_div_iff₀ hK]
      have hν : -K ≤ ν := (abs_le.mp h).1
      linarith
    have h2 : ν / K ≤ 1 := by
      rw [div_le_iff₀ hK]
      have hν : ν ≤ K := (abs_le.mp h).2
      linarith
    rw [Real.sin_arcsin h1 h2, mul_div_cancel₀ ν hK.ne']
    simp

theorem adler_hasDerivAt (ν K x : ℝ) :
    HasDerivAt (fun φ : ℝ => ν - K * Real.sin φ) (-(K * Real.cos x)) x := by
  have hν : HasDerivAt (fun _ : ℝ => ν) 0 x := hasDerivAt_const x ν
  have hsin : HasDerivAt (fun φ : ℝ => K * Real.sin φ) (K * Real.cos x) x :=
    (Real.hasDerivAt_sin x).const_mul K
  have h := hν.sub hsin
  rw [zero_sub] at h
  convert h using 1

theorem relaxation_rate_sq (K ν : ℝ) (hK : 0 < K) (hν : |ν| ≤ K) :
    (K * Real.cos (Real.arcsin (ν / K))) ^ 2 = K ^ 2 - ν ^ 2 := by
  have hratio : |ν / K| ≤ 1 := by
    rw [abs_div, abs_of_pos hK]
    exact (div_le_one hK).mpr hν
  have hrest : 0 ≤ 1 - (ν / K) ^ 2 := by
    have hsq : (ν / K) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one (ν / K)).mpr hratio
    linarith
  rw [Real.cos_arcsin, mul_pow, Real.sq_sqrt hrest]
  field_simp [hK.ne']

theorem relaxation_rate_eq_sqrt (K ν : ℝ) (hK : 0 < K) (hν : |ν| ≤ K) :
    K * Real.cos (Real.arcsin (ν / K)) = Real.sqrt (K ^ 2 - ν ^ 2) := by
  have hnonneg : 0 ≤ K * Real.cos (Real.arcsin (ν / K)) :=
    mul_nonneg hK.le (Real.cos_arcsin_nonneg (ν / K))
  rw [← Real.sqrt_sq hnonneg]
  exact congrArg Real.sqrt (relaxation_rate_sq K ν hK hν)

/-- Below the edge the fixed point is attracting: the derivative equals `−√(K² − ν²) < 0`. -/
theorem stable_rate_neg (K ν : ℝ) (hK : 0 < K) (hν : |ν| < K) :
    -(K * Real.cos (Real.arcsin (ν / K))) = -Real.sqrt (K ^ 2 - ν ^ 2) ∧
      -(K * Real.cos (Real.arcsin (ν / K))) < 0 := by
  have hrate := relaxation_rate_eq_sqrt K ν hK hν.le
  have hrad : 0 < K ^ 2 - ν ^ 2 := by
    have hv : ν ^ 2 < K ^ 2 := (sq_lt_sq).mpr <| by
      rw [abs_of_pos hK]
      exact hν
    linarith
  refine ⟨congrArg Neg.neg hrate, ?_⟩
  rw [hrate]
  exact neg_lt_zero.mpr (Real.sqrt_pos.mpr hrad)

/-- Recovery time `τ = 1/√(K² − ν²)` satisfies `τ² = 1/((K − ν)(K + ν))`,
so `τ` diverges as `(K − ν)^{−1/2}` when `ν → K` with `K + ν` finite. -/
theorem recovery_time_sq (K ν : ℝ) (hK : 0 < K) (hlt : |ν| < K) :
    (1 / Real.sqrt (K ^ 2 - ν ^ 2)) ^ 2 = 1 / ((K - ν) * (K + ν)) := by
  have hrad : 0 < K ^ 2 - ν ^ 2 := by
    have hv : ν ^ 2 < K ^ 2 := (sq_lt_sq).mpr <| by
      rw [abs_of_pos hK]
      exact hlt
    linarith
  rw [div_pow, one_pow, Real.sq_sqrt hrad.le, radicand_factor]

/-- Above the edge, `T = 2π / √(ν² − K²)` is the positive solution of
`T² (ν² − K²) = (2π)²`. The integral evaluation of that period is in Rust. -/
theorem slip_period_algebra (ν K : ℝ) (h : K ^ 2 < ν ^ 2) :
    (2 * Real.pi / Real.sqrt (ν ^ 2 - K ^ 2)) ^ 2 * (ν ^ 2 - K ^ 2)
      = (2 * Real.pi) ^ 2 := by
  have hpos : 0 < ν ^ 2 - K ^ 2 := sub_pos.mpr h
  have hs : (Real.sqrt (ν ^ 2 - K ^ 2)) ^ 2 = ν ^ 2 - K ^ 2 := Real.sq_sqrt hpos.le
  calc
    (2 * Real.pi / Real.sqrt (ν ^ 2 - K ^ 2)) ^ 2 * (ν ^ 2 - K ^ 2)
        = (2 * Real.pi) ^ 2 / (Real.sqrt (ν ^ 2 - K ^ 2)) ^ 2 * (ν ^ 2 - K ^ 2) := by
          rw [div_pow]
    _ = (2 * Real.pi) ^ 2 / (ν ^ 2 - K ^ 2) * (ν ^ 2 - K ^ 2) := by
          rw [hs]
    _ = (2 * Real.pi) ^ 2 := by
          field_simp [hpos.ne']

/-! ## Axiom audit. Standard foundations only; no declaration in this file is an `axiom`. -/

#print axioms waiting_term_eq
#print axioms second_moment_term
#print axioms summable_discrete_mass_iff
#print axioms summable_discrete_mean_iff
#print axioms summable_discrete_second_moment_iff
#print axioms mu_boundary
#print axioms second_moment_implies_mean
#print axioms delta_branches_meet
#print axioms naam_jap_mu_from_delta
#print axioms chi_delta_from_mu
#print axioms chi_delta_two_decimals
#print axioms muR_eq_beta
#print axioms two_H_minus_one_eq_beta
#print axioms subject8_before
#print axioms subject8_during_after
#print axioms manneville_mu_identity
#print axioms mu_of_z_two
#print axioms mu_of_z_nine_quarters
#print axioms mu_of_z_three
#print axioms z_of_mu
#print axioms z_from_reported_mu
#print axioms nine_quarters_sits_between
#print axioms radicand_factor
#print axioms adler_fixed_point_iff
#print axioms adler_hasDerivAt
#print axioms relaxation_rate_sq
#print axioms relaxation_rate_eq_sqrt
#print axioms stable_rate_neg
#print axioms recovery_time_sq
#print axioms slip_period_algebra

end Grigolini2026
