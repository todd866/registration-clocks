module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Nth
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Inverse concentration, prime returns and the order of time

Variance is squared norm in a real space of centred signals. A bound
on negative correlations converts a small pooled variance into a lower
bound on the dimension of any common linear realisation.
-/
public noncomputable section
namespace PrimeTime
open Real Filter
open scoped RealInnerProductSpace Topology
variable {I : Type*} [Fintype I] {d : ℕ}

/-- Coordinates in a proposed d-dimensional realisation. -/
def dot (x y : Fin d → ℝ) := ∑ k, x k * y k
def pool (w : I → ℝ) (x : I → Fin d → ℝ) (a b : Fin d) :=
  ∑ i, w i * x i a * x i b

theorem trace_id (w : I → ℝ) (x : I → Fin d → ℝ) (unit : ∀ i, dot (x i) (x i) = 1)
    (mass : ∑ i, w i = 1) : ∑ a, pool w x a a = 1 := by
  unfold pool
  rw [Finset.sum_comm]
  unfold dot at unit
  simp_rw [mul_assoc, ← Finset.mul_sum, unit, mul_one]
  exact mass

theorem square_id (w : I → ℝ) (x : I → Fin d → ℝ) :
    ∑ a, ∑ b, (pool w x a b)^2 =
    ∑ i, ∑ j, w i * w j * (dot (x i) (x j))^2 := by
  have h : ∀ a b, (pool w x a b)^2 =
      ∑ i, ∑ j, w i * w j * (x i a * x j a) * (x i b * x j b) := by
    intro a b
    unfold pool
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [h]
  have swap : ∀ a, (∑ b, ∑ i, ∑ j, w i * w j * (x i a * x j a) * (x i b * x j b)) =
      ∑ i, ∑ j, ∑ b, w i * w j * (x i a * x j a) * (x i b * x j b) := by
    intro a
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  simp_rw [swap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  unfold dot
  ring

theorem frame_bound (w : I → ℝ) (x : I → Fin d → ℝ)
    (unit : ∀ i, dot (x i) (x i) = 1) (mass : ∑ i, w i = 1) :
    1 ≤ (d:ℝ) * ∑ i, ∑ j, w i * w j * (dot (x i) (x j))^2 := by
  rw [← square_id]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin d => (1:ℝ)) (fun a => pool w x a a)
  simp only [one_mul, trace_id w x unit mass, one_pow, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun a _ =>
    Finset.single_le_sum (f := fun b => (pool w x a b)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ a)

/-- V is the measured variance of a weighted mean of signals of unit
variance. No independence, Gaussianity or equal weights are assumed. -/
theorem inverse (w : I → ℝ) (x : I → Fin d → ℝ)
    (unit : ∀ i, dot (x i) (x i) = 1) (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    {δ V : ℝ} (floor : ∀ i j, -δ ≤ dot (x i) (x j))
    (variance : ∑ i, ∑ j, w i * w j * dot (x i) (x j) = V) :
    1 ≤ (d:ℝ) * ((1-δ)*V+δ) := by
  apply (frame_bound w x unit mass).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have top : ∀ i j, dot (x i) (x j) ≤ 1 := by
    intro i j
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (x i) (x j)
    unfold dot at unit ⊢
    simp only [sq, unit] at h
    nlinarith
  apply le_trans (b := ∑ i, ∑ j,
    ((1-δ)*(w i * w j * dot (x i) (x j)) + δ*(w i*w j)))
  · apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have h : (dot (x i) (x j))^2 ≤ (1-δ)*dot (x i) (x j)+δ := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (top i j)) (sub_nonneg.mpr (floor i j))]
    apply (mul_le_mul_of_nonneg_left h (mul_nonneg (hw i) (hw j))).trans
    exact le_of_eq (by ring)
  · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, mass, mul_one, variance]
    rw [mass,mul_one]


/-- The same fixed signal space must realise every refinement. When
the variance and the allowed cancellation both vanish, it cannot have
finite dimension. Signals can be different at different resolutions. -/
theorem unbounded {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : (n : ℕ) → Fin (n+1) → E) (w : (n : ℕ) → Fin (n+1) → ℝ)
    (unit : ∀ n i, ‖x n i‖ = 1) (hw : ∀ n i, 0 ≤ w n i) (mass : ∀ n, ∑ i, w n i = 1)
    (δ V : ℕ → ℝ) (floor : ∀ n i j, -δ n ≤ ⟪x n i, x n j⟫)
    (variance : ∀ n, ∑ i, ∑ j, w n i * w n j * ⟪x n i, x n j⟫ = V n)
    (hd : Tendsto δ atTop (𝓝 0)) (hv : Tendsto V atTop (𝓝 0)) :
    ¬ FiniteDimensional ℝ E := by
  intro hf
  let b := stdOrthonormalBasis ℝ E
  let f := fun y : E => fun k => ⟪y, b k⟫
  have iso : ∀ y z, dot (f y) (f z) = ⟪y,z⟫ := by
    intro y z
    rw [← b.sum_inner_mul_inner y z]
    exact Finset.sum_congr rfl fun k _ => by dsimp [f]; rw [real_inner_comm z (b k)]
  have bound : ∀ n, 1 ≤ (Module.finrank ℝ E:ℝ) * ((1-δ n)*V n+δ n) := by
    intro n
    apply inverse (w n) (fun i => f (x n i)) _ (hw n) (mass n)
    · simpa only [iso] using floor n
    · simpa only [iso] using variance n
    · intro i
      rw [iso,real_inner_self_eq_norm_sq,unit,one_pow]
  have h := ((((tendsto_const_nhds (x := (1:ℝ))).sub hd).mul hv).add hd).const_mul
    (Module.finrank ℝ E:ℝ)
  have hn := ge_of_tendsto h (Eventually.of_forall bound)
  norm_num at hn

/-- Equal and opposite copies concentrate perfectly in one dimension. -/
theorem cancellation (z : ℝ) : (1/2:ℝ)*z + (1/2:ℝ)*(-z) = 0 := by ring

/-- One uncertain speed preserves the order of every pair of times. -/
theorem ordered_scalar (a b : ℝ) (ha : 0 < a) :
    StrictMono (fun t : ℝ => a*t+b) := fun _ _ h => by
  exact add_lt_add_left (mul_lt_mul_of_pos_left h ha) _


/-- One p-ary refinement of a residue r modulo B. -/
theorem branch {B p r j : ℕ} (hr : r < B) (hj : j < p) :
    (r+B*j) % B = r ∧ (r+B*j) % (B*p) = r+B*j := by
  constructor
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  · apply Nat.mod_eq_of_lt
    have h := Nat.mul_le_mul_left B hj
    rw [Nat.mul_succ] at h
    omega

theorem distinct_children {B r i j : ℕ} (hb : 0 < B)
    (h : r+B*i = r+B*j) : i = j :=
  Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel h)

/-- Each prime-power return contributes one copy of log p. -/
def record (n : ℕ) := ∑ k ∈ n.divisors, ArithmeticFunction.vonMangoldt k

theorem integer_return {n : ℕ} (hn : 0 < n) : exp (record n) = n := by
  unfold record
  rw [ArithmeticFunction.vonMangoldt_sum,exp_log (by positivity)]

/-- A finite set of readings has an arbitrarily late exact replica. -/
theorem later_copy (n limit : ℕ) (s : Finset ℕ) (pos : ∀ p ∈ s, 0 < p) :
    ∃ m > limit, ∀ p ∈ s, m % p = n % p := by
  let B := ∏ p ∈ s, p
  have hb : 0 < B := Finset.prod_pos pos
  refine ⟨n+B*(limit+1),?_,?_⟩
  · have h := Nat.mul_le_mul_right (limit+1) (show 1 ≤ B from hb)
    omega
  · intro p hp
    have h : p ∣ B := Finset.dvd_prod_of_mem id hp
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h _), add_zero,
      Nat.mod_mod]

/-- Continuity for the topology generated by all positive residue clocks.
At each fixed tick and tolerance a finite observation must suffice. -/
def stable (F : ℕ → ℝ) := ∀ n, 0 < n → ∀ ε : ℝ, 0 < ε →
  ∃ s : Finset ℕ, (∀ p ∈ s, 0 < p) ∧
    ∀ m, 0 < m → (∀ p ∈ s, m % p = n % p) → |F m-F n| < ε

theorem order_obstruction (F : ℕ → ℝ) (h : stable F)
    (mono : Monotone F) {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    F n = F m := by
  apply le_antisymm (mono hnm)
  by_contra! gap
  obtain ⟨s,hp,small⟩ := h n hn _ (sub_pos.mpr gap)
  obtain ⟨j,hj,same⟩ := later_copy n m s hp
  have near := small j (by omega) same
  linarith [le_abs_self (F j-F n), mono hj.le]

theorem log_record_unstable (n : ℕ) (hn : 0 < n) (s : Finset ℕ)
    (hp : ∀ p ∈ s, 0 < p) (R : ℝ) :
    ∃ m : ℕ, (∀ p ∈ s, m % p = n % p) ∧ record n + R < record m := by
  obtain ⟨k,hk⟩ := exists_nat_gt (exp (record n + R))
  obtain ⟨m,hm,same⟩ := later_copy n (k+n) s hp
  refine ⟨m,same,?_⟩
  rw [← exp_lt_exp,integer_return (by omega : 0 < m)]
  exact hk.trans (by exact_mod_cast (show k < m by omega))


/-- Tick t means positive integer t+1. Each return of a p-clock
pays p, so its full-period mean is one. -/
def hit (p t : ℕ) : ℝ := if p ∣ t+1 then p else 0
def signal (p t : ℕ) : ℝ := (hit p t - 1)/sqrt ((p:ℝ)-1)

theorem hit_sum {p M : ℕ} (hp : p ∣ M) :
    ∑ t ∈ Finset.range M, hit p t = M := by
  unfold hit
  rw [← Finset.sum_filter,Finset.sum_const,Nat.card_multiples,nsmul_eq_mul]
  exact_mod_cast Nat.div_mul_cancel hp

theorem centred {p M : ℕ} (hp : p ∣ M) :
    ∑ t ∈ Finset.range M, signal p t = 0 := by
  unfold signal
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hit_sum hp]
  simp

theorem joint_hit {p q : ℕ} (h : p.Coprime q) (t : ℕ) :
    hit p t * hit q t = hit (p*q) t := by
  have iff : p*q ∣ t+1 ↔ p ∣ t+1 ∧ q ∣ t+1 :=
    ⟨fun a => ⟨dvd_of_mul_right_dvd a,dvd_of_mul_left_dvd a⟩,
     fun a => h.mul_dvd_of_dvd_of_dvd a.1 a.2⟩
  unfold hit
  by_cases a : p ∣ t+1 <;> by_cases b : q ∣ t+1 <;> simp [iff,a,b]

theorem orthogonal {p q M : ℕ} (hp : p ∣ M) (hq : q ∣ M) (h : p.Coprime q) :
    ∑ t ∈ Finset.range M, signal p t * signal q t = 0 := by
  have eq : ∀ t, signal p t * signal q t =
      (hit (p*q) t - hit p t - hit q t + 1)/(sqrt ((p:ℝ)-1)*sqrt ((q:ℝ)-1)) := by
    intro t
    unfold signal
    rw [div_mul_div_comm,← joint_hit h]
    ring
  simp_rw [eq]
  rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_sub_distrib,hit_sum hp,hit_sum hq,
      hit_sum (h.mul_dvd_of_dvd_of_dvd hp hq)]
  simp

theorem energy {p M : ℕ} (hp : 1 < p) (hd : p ∣ M) :
    ∑ t ∈ Finset.range M, signal p t * signal p t = M := by
  have pos : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp)
  have eq : ∀ t, signal p t * signal p t =
      (((p:ℝ)-2) * hit p t + 1) / ((p:ℝ)-1) := by
    intro t
    unfold signal
    rw [div_mul_div_comm,← sq,← sq,Real.sq_sqrt pos.le]
    unfold hit
    split <;> ring
  simp_rw [eq]
  rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,hit_sum hd,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul,div_eq_iff pos.ne']
  ring

def average (p : I → ℕ) (t : ℕ) :=
  (∑ i, signal (p i) t) / (Fintype.card I:ℝ)

theorem mean_square (p : I → ℕ) (prime : ∀ i, (p i).Prime)
    (different : Function.Injective p) {M : ℕ} (divides : ∀ i, p i ∣ M)
    (hm : 0 < M) [Nonempty I] :
    (∑ t ∈ Finset.range M, (average p t)^2) / M = 1 / (Fintype.card I:ℝ) := by
  classical
  have hrow : ∀ i, (∑ t ∈ Finset.range M, signal (p i) t * ∑ j, signal (p j) t) = M := by
    intro i
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm,Finset.sum_eq_single i]
    · exact energy (prime i).one_lt (divides i)
    · intro j _ hj
      exact orthogonal (divides i) (divides j)
        ((Nat.coprime_primes (prime i) (prime j)).mpr (different.ne hj.symm))
    · simp
  unfold average
  simp_rw [div_pow, sq (∑ _i, _),Finset.sum_mul]
  rw [← Finset.sum_div,Finset.sum_comm]
  simp_rw [hrow]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hcard : 0 < Fintype.card I := Fintype.card_pos
  field_simp

theorem bounded_below {p : ℕ} (hp : 1 < p) (t : ℕ) : -1 ≤ signal p t := by
  have h : (1:ℝ) ≤ p-1 := by
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hs : 1 ≤ sqrt ((p:ℝ)-1) := by simpa using Real.sqrt_le_sqrt h
  have hh : 0 ≤ hit p t := by unfold hit; split <;> positivity
  unfold signal
  apply (le_div_iff₀ (by linarith : 0 < sqrt ((p:ℝ)-1))).mpr
  linarith

/-- Accumulating positive durations adds the order absent from an
instantaneous phase record. -/
def clock (p : I → ℕ) (n : ℕ) := ∑ t ∈ Finset.range n, (1 + average p t / 2)

theorem forward (p : I → ℕ) (prime : ∀ i, (p i).Prime) [Nonempty I] :
    StrictMono (clock p) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h : -1 ≤ average p n := by
    unfold average
    apply (le_div_iff₀ (by positivity : (0:ℝ) < Fintype.card I)).mpr
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bounded_below (prime i).one_lt n)
    simpa [mul_comm] using h
  unfold clock
  rw [Finset.sum_range_succ]
  linarith


/-- A full return survives even when its time share becomes small. -/
theorem aligned (p : I → ℕ) (prime : ∀ i, (p i).Prime) [Nonempty I]
    {t : ℕ} (h : ∀ i, p i ∣ t+1) : 1 ≤ average p t := by
  have hs : ∀ i, 1 ≤ signal (p i) t := by
    intro i
    have h2 : (2:ℝ) ≤ p i := by exact_mod_cast (prime i).two_le
    have hl : 1 ≤ (p i:ℝ)-1 := by linarith
    have hh : 1 ≤ sqrt ((p i:ℝ)-1) := by simpa using Real.sqrt_le_sqrt hl
    unfold signal hit
    rw [ite_eq_left (h i),le_div_iff₀ (by linarith : 0 < sqrt ((p i:ℝ)-1))]
    nlinarith [Real.sq_sqrt (show 0 ≤ (p i:ℝ)-1 by linarith)]
  unfold average
  apply (le_div_iff₀ (by positivity : (0:ℝ) < Fintype.card I)).mpr
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)

/-- A common period for each pair lets us compare distinct resolutions
without choosing a uniform random integer from an infinite set. -/
def overlap (p q : ℕ) :=
  (∑ t ∈ Finset.range (p*q), signal p t * signal q t) / ((p*q:ℕ):ℝ)

theorem prime_overlap {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    overlap p q = if p=q then 1 else 0 := by
  unfold overlap
  split
  next h =>
    subst q
    have := hp.pos
    rw [energy hp.one_lt (dvd_mul_right _ _),div_self (by positivity)]
  next h =>
    rw [orthogonal (dvd_mul_right _ _) (dvd_mul_left _ _) ((Nat.coprime_primes hp hq).mpr h)]
    simp

/-- A single scalar tick generates all the channels. Any space realising
their measured pairwise overlaps must have infinite linear dimension. -/
theorem prime_dimension {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E) (realise : ∀ p q, p.Prime → q.Prime → ⟪f p,f q⟫ = overlap p q) :
    ¬ FiniteDimensional ℝ E := by
  let P := Nat.nth Nat.Prime
  have prime : ∀ n, (P n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime
  have inj : Function.Injective P := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  let x := fun n (i : Fin (n+1)) => f (P i.val)
  let v := fun n : ℕ => 1 / ((n:ℝ)+1)
  let w := fun n (_ : Fin (n+1)) => v n
  have gram : ∀ n (i j : Fin (n+1)), ⟪x n i,x n j⟫ = if i=j then 1 else 0 := by
    intro n i j
    simp only [x,realise _ _ (prime _) (prime _),prime_overlap (prime _) (prime _),
      inj.eq_iff, ← Fin.ext_iff]
  have mass : ∀ n, ∑ i, w n i = 1 := by
    intro n
    simp [w,v]
    field_simp
  have hv : Tendsto v atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ (n:ℝ)+1 by linarith) tendsto_natCast_atTop_atTop)
  apply unbounded x w _ _ mass (fun _ => 0) v _ _ tendsto_const_nhds hv
  · intro n i
    have h := gram n i i
    rw [real_inner_self_eq_norm_sq,ite_eq_left rfl] at h
    nlinarith [norm_nonneg (x n i)]
  · intro n i
    unfold w v
    positivity
  · intro n i j
    rw [gram]
    split <;> norm_num
  · intro n
    simp only [gram,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,
      ite_true]
    exact (Finset.sum_mul (s := Finset.univ) (f := w n) (a := v n)).symm.trans
      (by rw [mass,one_mul])

#print axioms trace_id
#print axioms square_id
#print axioms frame_bound
#print axioms inverse
#print axioms unbounded
#print axioms cancellation
#print axioms ordered_scalar
#print axioms branch
#print axioms distinct_children
#print axioms integer_return
#print axioms later_copy
#print axioms order_obstruction
#print axioms log_record_unstable
#print axioms hit_sum
#print axioms centred
#print axioms joint_hit
#print axioms orthogonal
#print axioms energy
#print axioms mean_square
#print axioms bounded_below
#print axioms forward
#print axioms aligned
#print axioms prime_overlap
#print axioms prime_dimension
end PrimeTime
