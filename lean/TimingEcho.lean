module
public import ClockShadow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# One clock, a delayed challenge and a dimension test

The first preparation and the later probe use the same pulse at
different delays. Only a binary observation ("no report yet") is needed
per independent start. Population probabilities and confidence bounds
on those probabilities enter at different points in the argument.
-/
public noncomputable section
namespace TimingEcho
open ClockShadow Real Filter
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d m : ℕ}

/-- One fixed delay line. Integer translation followed by reflection and
a second translation. The probe samples the origin after this sequence. -/
def forward (t : ℤ) (f : ℤ → ℝ) (n : ℤ) := f (n - t)
def reflect (f : ℤ → ℝ) (n : ℤ) := f (-n)

theorem return_sample (f : ℤ → ℝ) (i j : ℤ) :
    forward j (reflect (forward i f)) 0 = f (j-i) := by simp [forward, reflect]

abbrev Line := lp (fun _ : ℤ => ℝ) 2
def pulse (i : ℤ) : Line := lp.single 2 i 1

theorem pulse_at (i j : ℤ) : pulse i j = if i = j then 1 else 0 := by
  simp [pulse,lp.single_apply,Pi.single_apply,eq_comm]

theorem pulse_inner (i j : ℤ) : ⟪pulse i, pulse j⟫ = if i = j then 1 else 0 := by
  unfold pulse
  rw [lp.inner_single_left]
  simp [lp.single_apply,Pi.single_apply]

theorem pulse_unit (i : ℤ) : ‖pulse i‖ = 1 := by
  have h := pulse_inner i i
  rw [real_inner_self_eq_norm_sq, ite_eq_left rfl] at h
  nlinarith [norm_nonneg (pulse i)]

theorem echo_is_inner (i j : ℤ) :
    forward j (reflect (forward i (pulse 0))) 0 = ⟪pulse i, pulse j⟫ := by
  rw [return_sample, pulse_at, pulse_inner]
  simp [eq_comm,sub_eq_zero]

/-- Every nonnegative delay gives exactly the previous smooth
trajectory and the same sharp extremal crossing, for all times. -/
theorem same_history (i : ℕ) (s : ℝ) :
    readout (shear s (pulse i, pulse (-1))) = (s^2,2*s) ∧
    total (pulse i + s • pulse (-1)) (pulse (-1)) = 2+s^2 := by
  apply crossing _ _ (pulse_unit _) (pulse_unit _)
  rw [pulse_inner, ite_eq_right (by omega)]

/-- h is the length of the waiting window. base is minus the baseline
report strength, as in ClockShadow. The extra unit is the spectator. -/
def minus (base h : ℝ) (u v : E) := survival base h (1 + ‖u-v‖^2)
def plus (base h : ℝ) (u v : E) := survival base h (1 + ‖u+v‖^2)
def contrast (h p q : ℝ) := (log p - log q)/(4*log (1+h))

theorem polarization (base h : ℝ) (hh : 0 < h) (u v : E) :
    contrast h (minus base h u v) (plus base h u v) = ⟪u,v⟫ := by
  have hl := log_pos (by linarith : 1 < 1+h)
  unfold contrast minus plus
  rw [log_survival,log_survival,norm_add_sq_real,norm_sub_sq_real, div_eq_iff (by positivity)]
  ring

theorem common_gain {p q c : ℝ} (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) (h : ℝ) :
    contrast h (c*p) (c*q) = contrast h p q := by
  unfold contrast
  rw [log_mul hc.ne' hp.ne',log_mul hc.ne' hq.ne', add_sub_add_left_eq_sub]

theorem single_probe (base h : ℝ) (hh : 0 < h) (i j : ℤ) :
    contrast h (minus base h (pulse i) (pulse j)) (plus base h (pulse i) (pulse j)) =
    if i = j then 1 else 0 := by rw [polarization base h hh, pulse_inner]

theorem raw_echo (base h : ℝ) (i j : ℤ) :
    minus base h (pulse i) (pulse j) - plus base h (pulse i) (pulse j) =
    if i = j then survival base h 1 - survival base h 5 else 0 := by
  unfold minus plus
  rw [norm_sub_sq_real,norm_add_sq_real,pulse_inner,pulse_unit,pulse_unit]
  split <;> norm_num

theorem peak_positive (base h : ℝ) (hh : 0 < h) :
    0 < survival base h 1 - survival base h 5 := by
  apply sub_pos.mpr
  exact lt_of_not_ge (by rw [survival_order hh]; norm_num)

/-- On a complete grid the mean squared contrast concentrates at zero.
Its maximum on the matched delay stays one. -/
theorem grid_moment (base h : ℝ) (hh : 0 < h) (i : Fin d) :
    (∑ j : Fin d, (contrast h
      (minus base h (pulse i.val) (pulse j.val))
      (plus base h (pulse i.val) (pulse j.val)))^2) / d = 1/(d:ℝ) := by
  simp [single_probe base h hh, ← Fin.ext_iff]


/-- Replacing one pulse by independently adjustable pulses makes each
delay a separate memory test. A single clock can be probed repeatedly
on new preparations, one chosen delay per trial. -/
def train (a : Fin d → ℝ) : Line := ∑ i, a i • pulse i.val

theorem train_coeff (a : Fin d → ℝ) (j : Fin d) :
    ⟪train a, pulse j.val⟫ = a j := by
  simp [train,sum_inner,real_inner_smul_left,pulse_inner,← Fin.ext_iff]

def decoded (base h : ℝ) (a : Fin d → ℝ) (j : Fin d) :=
  contrast h (minus base h (train a) (pulse j.val)) (plus base h (train a) (pulse j.val))

theorem train_recovers (base h : ℝ) (hh : 0 < h) (a : Fin d → ℝ) :
    decoded base h a = a := by
  funext j
  exact (polarization base h hh _ _).trans (train_coeff a j)

/-- This bound is for an encoder of *all* the preparation dependence
and a differentiable vector of decoded responses near one input.
Differentiability of the state and readout, not just their composite,
is required. -/
theorem smooth_memory (base h : ℝ) (hh : 0 < h)
    (encode : (Fin d → ℝ) → (Fin m → ℝ))
    (probe : (Fin m → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (he : DifferentiableAt ℝ encode x) (hp : DifferentiableAt ℝ probe (encode x))
    (model : ∀ᶠ a in nhds x, probe (encode a) = decoded base h a) : d ≤ m := by
  have localId : probe ∘ encode =ᶠ[nhds x] id := by
    filter_upwards [model] with a ha
    exact ha.trans (train_recovers base h hh a)
  have hcomp := hp.hasFDerivAt.comp x he.hasFDerivAt
  have hid : HasFDerivAt (probe ∘ encode) (ContinuousLinearMap.id ℝ (Fin d → ℝ)) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq localId
  have left : Function.LeftInverse (fderiv ℝ probe (encode x)) (fderiv ℝ encode x) := by
    intro a
    exact DFunLike.congr_fun (hcomp.unique hid) a
  have hdim := LinearMap.finrank_le_finrank_of_injective
    (f := (fderiv ℝ encode x).toLinearMap) left.injective
  simpa using hdim


/-- Every matrix consistent with the cellwise absolute bounds is
invertible. The radius need not be identical across cells. -/
def separated (lo hi : Matrix (Fin d) (Fin d) ℝ) :=
  ∀ i, ∑ j ∈ Finset.univ.erase i, hi i j < lo i i

theorem robust_rank (M lo hi : Matrix (Fin d) (Fin d) ℝ) (gap : separated lo hi)
    (diag : ∀ i, lo i i ≤ |M i i|) (off : ∀ i j, i ≠ j → |M i j| ≤ hi i j) :
    M.rank = d := by
  have hM : M.det ≠ 0 := by
    apply det_ne_zero_of_sum_row_lt_diag
    intro i
    simp only [Real.norm_eq_abs]
    apply lt_of_le_of_lt _ ((gap i).trans_le (diag i))
    exact Finset.sum_le_sum fun j hj => off i j (Finset.mem_erase.mp hj).1.symm
  simpa using Matrix.rank_of_det_ne_zero hM

theorem factor_bound (A : Matrix (Fin d) (Fin m) ℝ) (B : Matrix (Fin m) (Fin d) ℝ)
    (lo hi : Matrix (Fin d) (Fin d) ℝ) (gap : separated lo hi)
    (diag : ∀ i, lo i i ≤ |(A*B) i i|)
    (off : ∀ i j, i ≠ j → |(A*B) i j| ≤ hi i j) : d ≤ m := by
  have h := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)
  rwa [robust_rank (A*B) lo hi gap diag off] at h

/-- Finite stochastic memory: rows of A describe the distribution of
the memory after preparation. The two decoders depend only on that
memory and the chosen challenge. No positivity hypotheses are required
for this linear algebra step. Use raw probability differences here. -/
theorem stochastic_memory (A : Matrix (Fin d) (Fin m) ℝ)
    (B C : Matrix (Fin m) (Fin d) ℝ) (lo hi : Matrix (Fin d) (Fin d) ℝ)
    (gap : separated lo hi)
    (diag : ∀ i, lo i i ≤ |(A*B) i i - (A*C) i i|)
    (off : ∀ i j, i ≠ j → |(A*B) i j - (A*C) i j| ≤ hi i j) : d ≤ m := by
  apply factor_bound A (B-C) lo hi gap
  · simpa only [Matrix.mul_sub, Matrix.sub_apply] using diag
  · simpa only [Matrix.mul_sub, Matrix.sub_apply] using off

/-- A quadratic model has a different factorisation. These are log
contrasts, with rows of U the prepared vectors and columns of V the
probe directions in a common m-dimensional orthonormal frame. -/
theorem quadratic_memory (U : Matrix (Fin d) (Fin m) ℝ) (V : Matrix (Fin m) (Fin d) ℝ)
    (P Q lo hi : Matrix (Fin d) (Fin d) ℝ) (h : ℝ)
    (model : ∀ i j, contrast h (P i j) (Q i j) = ∑ k, U i k * V k j)
    (gap : separated lo hi)
    (diag : ∀ i, lo i i ≤ |contrast h (P i i) (Q i i)|)
    (off : ∀ i j, i ≠ j → |contrast h (P i j) (Q i j)| ≤ hi i j) : d ≤ m := by
  apply factor_bound U V lo hi gap
  · simpa only [Matrix.mul_apply, model] using diag
  · simpa only [Matrix.mul_apply, model] using off

theorem identity_bound (A : Matrix (Fin d) (Fin m) ℝ) (B : Matrix (Fin m) (Fin d) ℝ)
    (h : ∀ i j, (A*B) i j = if i=j then (1:ℝ) else 0) : d ≤ m := by
  apply factor_bound A B (1 : Matrix (Fin d) (Fin d) ℝ) 0
  · intro i
    simp
  · intro i
    simp [h]
  · intro i j hij
    simp [h,hij]

theorem no_fixed_width (base h : ℝ) (hh : 0 < h) (m : ℕ) :
    ¬ ∃ a b : ℕ → Fin m → ℝ, ∀ i j : ℕ,
      contrast h (minus base h (pulse i) (pulse j)) (plus base h (pulse i) (pulse j))
        = ∑ k, a i k * b j k := by
  rintro ⟨a,b,hf⟩
  let A : Matrix (Fin (m+1)) (Fin m) ℝ := Matrix.of fun i k => a i.val k
  let B : Matrix (Fin m) (Fin (m+1)) ℝ := Matrix.of fun k j => b j.val k
  have he : ∀ i j, (A*B) i j = if i=j then (1:ℝ) else 0 := by
    intro i j
    simp only [A,B,Matrix.mul_apply,Matrix.of_apply,← hf,single_probe base h hh,
      Int.ofNat_inj, ← Fin.ext_iff]
  exact (Nat.not_succ_le_self m) (identity_bound A B he)


/-! #### From simultaneous probability intervals to a rank certificate -/

/-- True expected counts x,y and observed counts a,b. -/
theorem count_band {x y a b r : ℝ} (hx : |x-a| ≤ r) (hy : |y-b| ≤ r) :
    |a-b| - 2*r ≤ |x-y| ∧ |x-y| ≤ |a-b| + 2*r := by
  have h : |(x-y)-(a-b)| ≤ 2*r := by
    rw [show x-y-(a-b) = x-a-(y-b) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have g := abs_le.mp ((abs_abs_sub_abs_le_abs_sub (x-y) (a-b)).trans h)
  constructor <;> linarith

/-- Log differences are bounded using ordinary positive count bounds.
This avoids floating-point logarithms in the decision rule. -/
theorem log_band {x y L U : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hlx : L ≤ x) (hly : L ≤ y) (hux : x ≤ U) (huy : y ≤ U) :
    L*|log x-log y| ≤ |x-y| ∧ |x-y| ≤ U*|log x-log y| := by
  have ord : ∀ a b : ℝ, 0 < b → b ≤ a → L ≤ b → a ≤ U →
      L*|log a-log b| ≤ |a-b| ∧ |a-b| ≤ U*|log a-log b| := by
    intro a b hb hba hl hu
    have ha := hb.trans_le hba
    have hp := sub_nonneg.mpr (log_le_log hb hba)
    have x1 := log_le_sub_one_of_pos (div_pos ha hb)
    have x2 := log_le_sub_one_of_pos (div_pos hb ha)
    rw [log_div ha.ne' hb.ne'] at x1
    rw [log_div hb.ne' ha.ne'] at x2
    have ha' := (le_div_iff₀ ha).mp (show log b-log a+1 ≤ b/a by linarith)
    have hb' := (le_div_iff₀ hb).mp (show log a-log b+1 ≤ a/b by linarith)
    rw [abs_of_nonneg hp, abs_of_nonneg (sub_nonneg.mpr hba)]
    constructor
    · exact (mul_le_mul_of_nonneg_right hl hp).trans (by linarith)
    · exact le_trans (by linarith) (mul_le_mul_of_nonneg_right hu hp)
  rcases le_total x y with h | h
  · rw [abs_sub_comm (log x),abs_sub_comm x]
    exact ord y x hx h hlx huy
  · exact ord x y hy h hly hux

/-- A row test in count units. Put U above both diagonal counts
and L below both counts of every other cell in this row. -/
theorem log_row (x y : Fin d → ℝ) (i : Fin d) {L U low high : ℝ}
    (hp : ∀ j, 0 < x j) (hq : ∀ j, 0 < y j) (hl : 0 < L)
    (lower : ∀ j, j ≠ i → L ≤ x j ∧ L ≤ y j)
    (upper : x i ≤ U ∧ y i ≤ U)
    (diag : low ≤ |x i-y i|)
    (off : ∑ j ∈ Finset.univ.erase i, |x j-y j| ≤ high)
    (gap : U*high < L*low) :
    ∑ j ∈ Finset.univ.erase i, |log (x j)-log (y j)| < |log (x i)-log (y i)| := by
  have hu := (hp i).trans_le upper.1
  have a : L*(∑ j ∈ Finset.univ.erase i, |log (x j)-log (y j)|) ≤ high := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum ?_) off
    intro j hj
    obtain ⟨hj1,hj2⟩ := lower j (Finset.mem_erase.mp hj).1
    exact (log_band (hp j) (hq j) hj1 hj2 (le_max_left _ _) (le_max_right _ _)).1
  have b := diag.trans (log_band (hp i) (hq i) (hp i).le (hq i).le upper.1 upper.2).2
  apply lt_of_mul_lt_mul_left _ (mul_pos hu hl).le
  linarith [mul_le_mul_of_nonneg_left a hu.le, mul_le_mul_of_nonneg_left b hl.le]

/-- Allocate the error across 2*d^2 cells after a two-sided tail
bound. The tail inequality and independence are external inputs. -/
theorem family_budget {cells k : ℕ} {r n : ℝ} (hn : 0 < n)
    (rad : (k:ℝ)*n ≤ 2*r^2) (budget : 40*(cells:ℝ) ≤ 2^k) :
    (cells:ℝ)* (2*exp (-(2*r^2/n))) ≤ 1/20 := by
  have he : (2:ℝ)^k ≤ exp (2*r^2/n) := by
    have hc : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    calc
      _ ≤ (exp 1)^k := pow_le_pow_left₀ (by norm_num) hc k
      _ = exp (k:ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := Real.exp_le_exp.mpr ((le_div_iff₀ hn).mpr rad)
  rw [Real.exp_neg,← div_eq_mul_inv,← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith


/-! #### Which clock sees a singularity? -/

open scoped Topology ContDiff

/-- The real overlap of M equally weighted rotating modes after
refocusing. Here t is measured in periods of the slowest moving mode. -/
def kernel (M : ℕ) (t : ℝ) :=
  (∑ k ∈ Finset.range M, Real.cos (k * (2*π*t))) / M

def phase (t : ℝ) := Complex.exp (((2*π*t : ℝ) : ℂ) * Complex.I)

theorem kernel_smooth (M : ℕ) : ContDiff ℝ ∞ (kernel M) := by
  unfold kernel
  fun_prop

theorem kernel_origin (M : ℕ) (hm : M ≠ 0) : kernel M 0 = 1 := by
  simp [kernel, hm]

theorem as_geometric_sum (M : ℕ) (t : ℝ) :
    kernel M t = (∑ k ∈ Finset.range M, phase t ^ k).re / M := by
  unfold kernel
  rw [Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  unfold phase
  rw [← Complex.exp_nat_mul, ← Complex.exp_ofReal_mul_I_re]
  push_cast
  rw [mul_assoc]

theorem adjacent_zero (M : ℕ) (hm : 1 < M) : kernel M (1/M) = 0 := by
  have hz : phase (1 / (M:ℝ)) = Complex.exp (2 * π * Complex.I / M) := by
    unfold phase
    congr 1
    push_cast
    ring
  rw [as_geometric_sum, hz, (Complex.isPrimitiveRoot_exp M (by omega)).geom_sum_eq_zero hm]
  simp

theorem away_bound (M : ℕ) (t : ℝ) (ht : phase t ≠ 1) :
    |kernel M t| ≤ (2/‖phase t-1‖) / M := by
  rw [as_geometric_sum,abs_div,abs_of_nonneg (show (0:ℝ) ≤ M by positivity)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (Complex.abs_re_le_norm _).trans
  apply (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr ht))).mpr
  rw [← norm_mul, geom_sum_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_pow,show ‖phase t‖ = 1 from Complex.norm_exp_ofReal_mul_I _,one_pow,norm_one]
  norm_num

theorem away_limit (t : ℝ) (ht : phase t ≠ 1) :
    Tendsto (fun M : ℕ => kernel M t) atTop (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have lim : Tendsto (fun M : ℕ => (2/‖phase t-1‖)/(M:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply squeeze_zero (fun _ => dist_nonneg) _ lim
  intro M
  simpa only [Real.dist_eq,sub_zero] using away_bound M t ht

/-- When the fastest frequency is bounded instead, compare equal
laboratory lags rather than equal fractions of a recurrence period. -/
theorem bounded_speed (M : ℕ) (hm : 0 < M) (s t : ℝ) :
    |kernel M (s/M) - kernel M (t/M)| ≤ 2*π*|s-t| := by
  have mp : (0:ℝ) < M := by exact_mod_cast hm
  unfold kernel
  rw [← sub_div, ← Finset.sum_sub_distrib,abs_div,abs_of_pos mp]
  apply (div_le_iff₀ mp).mpr
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have cap : (∑ _k ∈ Finset.range M, 2*π*|s-t|) = 2*π*|s-t| * M := by
    simp [mul_comm]
  rw [← cap]
  apply Finset.sum_le_sum
  intro k hk
  apply (Real.abs_cos_sub_cos_le _ _).trans
  rw [show k * (2*π*(s/M)) - k * (2*π*(t/M)) =
      (k/(M:ℝ)) * (2*π) * (s-t) by ring, abs_mul, abs_of_nonneg (show 0 ≤ (k/(M:ℝ))*(2*π) by positivity)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply mul_le_of_le_one_left (by positivity)
  apply (div_le_iff₀ mp).mpr
  rw [one_mul]
  exact_mod_cast (Finset.mem_range.mp hk).le


def spike (t : ℝ) : ℝ := if phase t = 1 then 1 else 0

theorem unit_phase (M : ℕ) (hm : M ≠ 0) (t : ℝ) (ht : phase t = 1) :
    kernel M t = 1 := by
  rw [as_geometric_sum]
  simp [ht, hm]

theorem pointwise (t : ℝ) : Tendsto (fun M : ℕ => kernel M t) atTop (𝓝 (spike t)) := by
  unfold spike
  split
  next ht =>
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with M hm
    exact (unit_phase _ hm.ne' t ht).symm
  next ht => exact away_limit t ht

theorem discontinuous : ¬ ContinuousAt spike 0 := by
  intro h
  have tend : Tendsto (fun M : ℕ => 1/(M:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have along : Tendsto (fun M : ℕ => spike (1/M)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (1:ℕ)] with M hm
    have hne : phase (1/(M:ℝ)) ≠ 1 := by
      intro he
      have hv := unit_phase M (by omega) _ he
      rw [adjacent_zero M hm] at hv
      norm_num at hv
    simp only [spike,ite_eq_right hne]
  have he := tendsto_nhds_unique (h.tendsto.comp tend) along
  simp [spike,phase] at he


/-- Every spacing on the grid. It also describes the exact periodic
aliases when a challenge exceeds the number of modes. -/
theorem grid_kernel (M k : ℕ) (hm : M ≠ 0) :
    kernel M (k / (M:ℝ)) = if M ∣ k then 1 else 0 := by
  let z := Complex.exp (2 * π * Complex.I / M)
  have hz : IsPrimitiveRoot z M := Complex.isPrimitiveRoot_exp M hm
  have hs : phase (k / (M:ℝ)) = z^k := by
    unfold phase z
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  split
  next h => exact unit_phase M hm _ (hs.trans ((hz.pow_eq_one_iff_dvd k).mpr h))
  next h =>
    have hne := mt (hz.pow_eq_one_iff_dvd k).mp h
    have hp : (z^k)^M = 1 := by rw [← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
    have hsum : (∑ j ∈ Finset.range M, (z^k)^j) = 0 := by
      have e := geom_sum_mul (z^k) M
      rw [hp,sub_self] at e
      exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hne)
    rw [as_geometric_sum,hs,hsum]
    simp

theorem kernel_even (M : ℕ) (t : ℝ) : kernel M (-t) = kernel M t := by
  simp [kernel]

theorem complete_grid (M : ℕ) (i j : Fin M) :
    kernel M (((i.val:ℝ)-j.val) / M) = if i=j then 1 else 0 := by
  have hm : M ≠ 0 := by have := i.isLt; omega
  have aux : ∀ a b : Fin M, b ≤ a →
      kernel M (((a.val:ℝ)-b.val) / M) = if a=b then 1 else 0 := by
    intro a b hab
    rw [← Nat.cast_sub (show b.val ≤ a.val from hab),grid_kernel M _ hm]
    have heq : M ∣ a.val - b.val ↔ a=b := by
      constructor
      · intro hd
        by_contra he
        have hpos : 0 < a.val-b.val := by omega
        have := Nat.le_of_dvd hpos hd
        omega
      · rintro rfl
        simp
    simp only [heq]
  rcases le_total j i with h|h
  · exact aux i j h
  · rw [← kernel_even,← neg_div,neg_sub,aux j i h]
    simp [eq_comm]


/-- A speed bound charges a minimum time for every resolved peak.
A uniform grid of n+1 preparations pays this cost n times. -/
theorem spacing_budget (K : ℝ → ℝ) {L η step : ℝ}
    (hl : ∀ s t, |K s - K t| ≤ L*|s-t|)
    (top : K 0 = 1) (hstep : 0 ≤ step) (away : K step ≤ η) (n : ℕ) :
    n*(1-η) ≤ L*(n*step) := by
  have h := hl 0 step
  rw [top,zero_sub,abs_neg,abs_of_nonneg hstep] at h
  have h1 : 1-η ≤ L*step := by linarith [le_abs_self (1-K step)]
  calc
    _ ≤ n*(L*step) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = _ := by ring

theorem no_fixed_speed {L : ℝ} (hl : ∀ M : ℕ, 1 < M → ∀ s t,
    |kernel M s - kernel M t| ≤ L*|s-t|) : False := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max L 1)
  have hm : 1 < M := by exact_mod_cast ((le_max_right _ _).trans_lt hM : (1:ℝ) < M)
  have mp : 0 < (M:ℝ) := by positivity
  have h := hl M hm 0 (1/M)
  rw [kernel_origin M (by omega),adjacent_zero M hm,sub_zero,abs_one,zero_sub,abs_neg,
    abs_of_pos (by positivity : 0 < 1/(M:ℝ)),← mul_div_assoc] at h
  linarith [(le_div_iff₀ mp).mp h, (le_max_left _ _).trans_lt hM]

/-! #### A finite boundary test for continuous state encoders

The topological input (Borsuk–Ulam) is external. The next results
establish the strict signs and exclude collisions on opposite faces.
-/

/-- A sufficient integer comparison for a signed margin at H=1/4.
p and q are expected counts, a and b observed counts. Swapping the
two roles treats the negative face. -/
theorem face_margin {p q a b r : ℝ} (hp : |p-a| ≤ r) (hq : |q-b| ≤ r)
    (pos : r < b) (test : 4*(b+r) < 3*(a-r)) :
    1/4 < contrast (1/4) p q := by
  rw [abs_le] at hp hq
  have h1 : 0 < q := by linarith
  have h2 : 0 < p := by linarith
  have h3 : q/p < 3/4 := (div_lt_iff₀ h2).mpr (by linarith)
  have hd := Real.log_le_sub_one_of_pos (div_pos h1 h2)
  rw [Real.log_div h1.ne' h2.ne'] at hd
  have lt := Real.log_pos (by norm_num : (1:ℝ) < 1+1/4)
  have le := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1+1/4)
  unfold contrast
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith

theorem flip_contrast (p q h : ℝ) :
    contrast h q p = -contrast h p q := by unfold contrast; ring

/-- If the face mesh is a 1/8-net and each coordinate of the contrast
changes by at most twice sup distance, every unseen true contrast
is within 1/4 of the neighbouring grid value. -/
theorem exclude_collision {X Y : Type*} [PseudoMetricSpace X]
    (state : X → Y) (probe : Y → ℝ) (x y u v : X)
    (hu : dist x u ≤ 1/8) (hv : dist y v ≤ 1/8)
    (lip : ∀ a b, |probe (state a) - probe (state b)| ≤ 2*dist a b)
    (pos : 1/4 < probe (state u)) (neg : probe (state v) < -(1/4)) :
    state x ≠ state y := by
  intro h
  have hx := abs_le.mp (lip x u)
  have hy := abs_le.mp (lip y v)
  rw [h] at hx
  linarith

#print axioms return_sample
#print axioms pulse_at
#print axioms pulse_inner
#print axioms pulse_unit
#print axioms echo_is_inner
#print axioms same_history
#print axioms polarization
#print axioms common_gain
#print axioms single_probe
#print axioms raw_echo
#print axioms peak_positive
#print axioms grid_moment
#print axioms train_coeff
#print axioms train_recovers
#print axioms smooth_memory
#print axioms robust_rank
#print axioms factor_bound
#print axioms stochastic_memory
#print axioms quadratic_memory
#print axioms identity_bound
#print axioms no_fixed_width
#print axioms count_band
#print axioms log_band
#print axioms log_row
#print axioms family_budget
#print axioms kernel_smooth
#print axioms kernel_origin
#print axioms as_geometric_sum
#print axioms adjacent_zero
#print axioms away_bound
#print axioms away_limit
#print axioms bounded_speed
#print axioms unit_phase
#print axioms pointwise
#print axioms discontinuous
#print axioms grid_kernel
#print axioms kernel_even
#print axioms complete_grid
#print axioms spacing_budget
#print axioms no_fixed_speed
#print axioms face_margin
#print axioms flip_contrast
#print axioms exclude_collision
end TimingEcho
