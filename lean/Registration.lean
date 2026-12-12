import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Event transitions and a countably connected substrate

Everything in this module is conditional on the chosen operators. No
measurement is assumed to identify a physical event or an infinite system.
-/
noncomputable section
namespace Registration

abbrev Pair := ℝ × ℝ
def mass (p : Pair) := p.1 + p.2
def imbalance (p : Pair) := p.1 - p.2

/-- The relaxation operator in equations 40 and 43. -/
def K (p : Pair) : Pair := ((p.1-p.2)/2, (p.2-p.1)/2)

/-- A symmetric transition. The eigenvalue on the difference mode is z. -/
def jump (z : ℝ) (p : Pair) : Pair :=
  (((1+z)*p.1+(1-z)*p.2)/2, ((1-z)*p.1+(1+z)*p.2)/2)

theorem K_kills_mass (p : Pair) : mass (K p) = 0 := by
  unfold mass K
  dsimp
  ring

theorem literal_one_step : K (1,0) = ((1:ℝ)/2, -(1:ℝ)/2) := by
  norm_num [K]

theorem jump_mass (z : ℝ) (p : Pair) : mass (jump z p) = mass p := by
  simp only [mass, jump]
  ring

theorem jump_nonneg (z : ℝ) (hz : -1 ≤ z) (hz' : z ≤ 1) (p : Pair)
    (h : 0 ≤ p.1) (k : 0 ≤ p.2) :
    0 ≤ (jump z p).1 ∧ 0 ≤ (jump z p).2 := by
  have a : 0 ≤ 1 + z := by linarith
  have b : 0 ≤ 1 - z := by linarith
  simp only [jump]
  constructor <;> positivity

theorem difference_after (n : ℕ) (z : ℝ) (p : Pair) :
    imbalance ((jump z)^[n] p) = z^n * imbalance p := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step (x : Pair) : imbalance (jump z x) = z * imbalance x := by
      simp only [imbalance, jump]
      ring
    rw [Function.iterate_succ_apply', step, ih, pow_succ]
    ring

theorem redraw (p : Pair) : jump 0 p = p - K p := by
  ext <;> simp [jump, K] <;> ring

theorem flip (p : Pair) : jump (-1) p = (p.2,p.1) := by
  ext <;> simp [jump] <;> ring

theorem literal_mixture (n : ℕ) (q : ℕ → ℝ) (p : Pair) :
    (∑ j ∈ Finset.range (n+1), q j * mass (K^[j] p)) = q 0 * mass p := by
  rw [Finset.sum_range_succ']
  simp [Function.iterate_succ_apply', K_kills_mass]

theorem transition_mixture (n : ℕ) (q : ℕ → ℝ) (p : Pair) (z : ℝ)
    (hq : ∑ j ∈ Finset.range (n+1), q j = 1) :
    (∑ j ∈ Finset.range (n+1), q j * mass ((jump z)^[j] p)) = mass p := by
  have hj (j : ℕ) : mass ((jump z)^[j] p) = mass p := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', jump_mass, ih]
  simp only [hj, ← Finset.sum_mul, hq, one_mul]

/-- Algebra in the Laplace domain. The survival transform is (1-u)/s,
u denotes the waiting transform, and the memory kernel is s*u/(1-u).
This is the equivalence on a single mode, conditional on the transforms. -/
theorem resolvent (s u z : ℝ) (hs : 0 < s) (hu : u < 1) (hz : u*z < 1) :
    (s + (1-z)*(s*u/(1-u))) * ((1-u)/s/(1-u*z)) = 1 := by
  have hu' : 1-u ≠ 0 := by linarith
  have hz' : 1-u*z ≠ 0 := by linarith
  rw [← mul_div_assoc, div_eq_iff hz', one_mul]
  field_simp
  ring

/-- Match the memory kernel on the difference mode. For nonzero kernel,
the eigenvalue must vanish if K has eigenvalue one on this mode. -/
theorem calibrated_redraw {z φ : ℝ} (hp : φ ≠ 0) (h : (1-z)*φ = φ) : z = 0 := by
  have eq : z * φ = 0 := by linarith
  exact (mul_eq_zero.mp eq).resolve_right hp

/-- If event intensity tends to zero, the union bound at any fixed
finite lag implies persistence tends to one. No assumption on the
shape of the inter-event distribution is needed beyond the bound. -/
theorem fixed_lag (L : ℕ) (p R : ℕ → ℝ)
    (hu : ∀ a, p a ≤ 1)
    (hl : ∀ a, 1 - ∑ j ∈ Finset.range L, R (a+j+1) ≤ p a)
    (hR : Filter.Tendsto R Filter.atTop (nhds 0)) :
    Filter.Tendsto p Filter.atTop (nhds 1) := by
  have h (j : ℕ) (_ : j ∈ Finset.range L) :
      Filter.Tendsto (fun a => R (a+j+1)) Filter.atTop (nhds 0) :=
    hR.comp (Filter.tendsto_atTop_mono (f := id) (fun a => by
      change a ≤ a+j+1
      omega) Filter.tendsto_id)
  have s := tendsto_finsetSum (Finset.range L) h
  simp only [Finset.sum_const_zero] at s
  have t := (tendsto_const_nhds (x := (1:ℝ))).sub s
  rw [sub_zero] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le t tendsto_const_nhds hl hu

/-- A sign change has a geometric number of underlying waiting times.
Their common Laplace transform is u, for independent fair redrawing. -/
theorem visible_transform {u : ℝ} (hu : 0 ≤ u) (hk : u < 1) :
    HasSum (fun k : ℕ => (u/2)^(k+1)) (u/(2-u)) := by
  have ht := (hasSum_geometric_of_lt_one (show 0 ≤ u/2 by linarith)
    (show u/2 < 1 by linarith)).mul_right (u/2)
  have e : (1-u/2)⁻¹ * (u/2) = u/(2-u) := by
    rw [inv_mul_eq_div, div_eq_div_iff (by linarith) (by linarith)]
    ring
  rw [e] at ht
  simpa only [pow_succ] using ht

/-- If flips are timed only by actual sign changes, the two conventions
give the same relaxation function in the Laplace domain. -/
theorem visible_kernel {u s : ℝ} (hu : u < 1) :
    2 * s * (u/(2-u)) / (1-u/(2-u)) = s*u/(1-u) := by
  have h : 0 < 2-u := by linarith
  have hv : 0 < 1-u/(2-u) := sub_pos.mpr ((div_lt_one h).mpr (by linarith))
  rw [div_eq_div_iff hv.ne' (by linarith)]
  field_simp
  ring

/-- A probe compares the retained sign with the parity of the detected
count. For one actual event, detection preserves the score and a missed
write negates it. This recursion presupposes independent detection. -/
def parityScore (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => p * parityScore p n + (1-p) * (-parityScore p n)

theorem parity_attenuation (p : ℝ) (n : ℕ) :
    parityScore p n = (2*p-1)^n := by
  induction n with
  | zero => simp [parityScore]
  | succ n ih => rw [parityScore, ih, pow_succ]; ring

theorem fair_blind (n : ℕ) : parityScore (1/2) (n+1) = 0 := by
  rw [parity_attenuation]
  norm_num

/-- For any bounded count distribution, the fair-detection score
retains just the no-event probability. This also holds at finite age. -/
theorem pooled_score (q : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), q j * parityScore (1/2) j) = q 0 := by
  rw [Finset.sum_range_succ']
  simp only [fair_blind, mul_zero, Finset.sum_const_zero, zero_add]
  simp [parityScore]

#print axioms parity_attenuation
#print axioms fair_blind
#print axioms pooled_score
#print axioms visible_transform
#print axioms visible_kernel
#print axioms calibrated_redraw
#print axioms fixed_lag

/-! A scalar mean of countably many coordinates. HasSum witnesses
convergence and the intended centre, including for signed inputs. -/
abbrev Field := ℕ → ℝ
def Center (w x : Field) (m : ℝ) := HasSum (fun i => w i * x i) m
def write (m u : ℝ) (x : Field) : Field := fun i => u + m - x i

theorem new_center {w x : Field} {m : ℝ} (hw : HasSum w 1) (hx : Center w x m)
    (u : ℝ) : Center w (write m u x) u := by
  have h := ((hw.mul_left (u+m)).sub hx)
  rw [mul_one, add_sub_cancel_right] at h
  unfold Center write
  convert h using 1
  funext i
  ring

theorem opposite_residual (m u : ℝ) (x : Field) (i : ℕ) :
    write m u x i - u = -(x i - m) := by
  unfold write
  ring

theorem two_writes (m u v : ℝ) (x : Field) (i : ℕ) :
    write u v (write m u x) i - v = x i - m := by
  unfold write
  ring

def perturb (x : Field) (j : ℕ) (d : ℝ) : Field :=
  fun i => x i + if i = j then d else 0

theorem perturbed_center {w x : Field} {m : ℝ} (hx : Center w x m) (j : ℕ) (d : ℝ) :
    Center w (perturb x j d) (m + w j*d) := by
  have h := HasSum.add hx (hasSum_ite_eq j (w j*d))
  unfold Center perturb
  convert h using 1
  funext i
  by_cases e : i = j
  · simp [e, mul_add]
  · simp [e]

/-- A changed input coordinate changes every *other* output even at a
fixed common innovation, provided its weight is positive. -/
theorem connected (x w : Field) (m u d : ℝ) (i j : ℕ) (hne : i ≠ j)
    (hw : 0 < w j) (hd : d ≠ 0) :
    write (m + w j*d) u (perturb x j d) i ≠ write m u x i := by
  have nz := mul_ne_zero hw.ne' hd
  simp only [write, perturb, ite_eq_right hne]
  intro h
  apply nz
  linarith

/-- There is a nonzero hidden difference beyond any finite set of local
probes. It is invisible to the global weighted mean as well. -/
theorem hidden_pair (w x : Field) (m : ℝ) (hw : ∀ j, 0 < w j) (hx : Center w x m)
    (F : Finset ℕ) : ∃ y : Field, Center w y m ∧ (∀ i ∈ F, y i = x i) ∧ y ≠ x := by
  let j := F.sup id + 1
  let k := j+1
  have hnj : j ≠ k := by unfold k; omega
  let y := perturb (perturb x j (w k)) k (-(w j))
  refine ⟨y, ?_, ?_, ?_⟩
  · have h := perturbed_center (perturbed_center hx j (w k)) k (-(w j))
    rw [show m + w j * w k + w k * -w j = m by ring] at h
    exact h
  · intro i hi
    have hl : i ≤ F.sup id := Finset.le_sup (f := id) hi
    have a : i ≠ j := by unfold j; omega
    have b : i ≠ k := by unfold k j; omega
    simp [y, perturb, a, b]
  · intro eq
    have h := congrFun eq j
    simp [y, perturb, hnj, (hw k).ne'] at h

/-- Fully supported countable weights. As r approaches 1 the effective
number of inputs increases while each individual influence shrinks. -/
def weights (r : ℝ) (i : ℕ) := (1-r)*r^i

theorem weights_pos {r : ℝ} (h : 0 < r) (k : r < 1) (i : ℕ) :
    0 < weights r i := mul_pos (sub_pos.mpr k) (pow_pos h i)

theorem normalized {r : ℝ} (h : 0 < r) (k : r < 1) :
    HasSum (weights r) 1 := by
  have p := (hasSum_geometric_of_lt_one h.le k).mul_left (1-r)
  rw [mul_inv_cancel₀ (sub_pos.mpr k).ne'] at p
  exact p

theorem squared {r : ℝ} (h : 0 < r) (k : r < 1) :
    HasSum (fun i => (weights r i)^2) ((1-r)/(1+r)) := by
  have hs : r^2 < 1 := by nlinarith
  have p := (hasSum_geometric_of_lt_one (sq_nonneg r) hs).mul_left ((1-r)^2)
  have e : (1-r)^2 * (1-r^2)⁻¹ = (1-r)/(1+r) := by
    rw [← div_eq_mul_inv, div_eq_div_iff (sub_pos.mpr hs).ne' (by linarith)]
    ring
  rw [e] at p
  convert p using 1
  funext i
  simp only [weights, mul_pow, ← pow_mul, Nat.mul_comm i 2]

/-- Deterministic Chebyshev step, given a conditional second moment bound.
No independence or convergence of a random series is asserted here. -/
theorem concentration {r σ ε prob second : ℝ} (he : 0 < ε)
    (moment : second ≤ σ^2*((1-r)/(1+r))) (tail : ε^2*prob ≤ second) :
    prob ≤ σ^2*((1-r)/(1+r))/ε^2 := by
  rw [le_div_iff₀ (by positivity), mul_comm prob]
  exact le_trans tail moment

#print axioms weights_pos
#print axioms normalized
#print axioms squared
#print axioms concentration
#print axioms K_kills_mass
#print axioms literal_one_step
#print axioms jump_mass
#print axioms jump_nonneg
#print axioms difference_after
#print axioms redraw
#print axioms flip
#print axioms literal_mixture
#print axioms transition_mixture
#print axioms resolvent
#print axioms new_center
#print axioms opposite_residual
#print axioms two_writes
#print axioms perturbed_center
#print axioms connected
#print axioms hidden_pair
end Registration
