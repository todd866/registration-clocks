module
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Competition and recovery on one graph

A vertex is live or quiet. At rate one in competition time a live
vertex samples a neighbour and goes quiet if the neighbour is live.
The main finite calculation controls changes in Hamming distance
when two copies use the same random threshold for the update.
-/
public noncomputable section
namespace LocalClock
open Real Set

def bit (x : Bool) : ℝ := if x then 1 else 0
def dist (x y : Bool) := |bit x-bit y|

/-- Drift of the discrepancy at one site with left and right loss
hazards p and q. The two copies use the same uniform threshold. -/
def change (x y : Bool) (p q : ℝ) : ℝ :=
  if x then (if y then |p-q| else -p) else (if y then -q else 0)

/-- Charge to i from directed neighbour j, under common loss rules. -/
def charge (xi yi xj yj : Bool) := change xi yi (bit xj) (bit yj)

theorem pair_cancellation (x y u v : Bool) :
    charge x y u v + charge u v x y ≤ 0 := by
  cases x <;> cases y <;> cases u <;> cases v <;> norm_num [charge,change,bit]

theorem shifted (x y : Bool) (p q r : ℝ) :
    change x y p r ≤ change x y p q + |q-r| := by
  cases x <;> cases y <;> simp only [change,ite_true,Bool.false_eq_true,ite_false]
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · linarith [le_abs_self (q-r)]
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact abs_sub_le p q r

variable {V : Type} [Fintype V]

def localRate (w : V → V → ℝ) (x : V → Bool) (i : V) :=
  ∑ j, w i j * bit (x j)

theorem site_bound (x y : V → Bool) (w : V → V → ℝ) (hw : ∀ i j, 0 ≤ w i j) (i : V) :
    change (x i) (y i) (localRate w x i) (localRate w y i) ≤
    ∑ j, w i j * charge (x i) (y i) (x j) (y j) := by
  cases hi : x i <;> cases hj : y i
  · simp [change,charge]
  · simp [charge,change,localRate, Finset.sum_neg_distrib]
  · simp [charge,change,localRate, Finset.sum_neg_distrib]
  · simp only [localRate,charge,change,ite_true,← Finset.sum_sub_distrib,← mul_sub]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul,abs_of_nonneg (hw i j)]

theorem nonexpanding (x y : V → Bool) (w : V → V → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i) :
    (∑ i, change (x i) (y i) (localRate w x i) (localRate w y i)) ≤ 0 := by
  let e := fun i j => w i j * charge (x i) (y i) (x j) (y j)
  have b : (∑ i, ∑ j, (e i j + e j i)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    apply Finset.sum_nonpos
    intro j _
    dsimp [e]
    rw [← hs i j,← mul_add]
    exact mul_nonpos_of_nonneg_of_nonpos (hw i j) (pair_cancellation _ _ _ _)
  simp only [Finset.sum_add_distrib] at b
  have eq : (∑ i, ∑ j, e j i) = ∑ i, ∑ j, e i j := Finset.sum_comm
  rw [eq] at b
  apply le_trans (Finset.sum_le_sum (fun i _ => site_bound x y w hw i))
  change (∑ i, ∑ j, e i j) ≤ 0
  linarith

/-- Only the discrepancy in the comparison copy's neighbourhood means
needs to be charged. No graph expansion hypothesis occurs here. -/
theorem comparison (x y : V → Bool) (w : V → V → ℝ) (q : ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i) :
    (∑ i, change (x i) (y i) (localRate w x i) q) ≤
    ∑ i, |localRate w y i - q| := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    shifted (x i) (y i) (localRate w x i) (localRate w y i) q)
  rw [Finset.sum_add_distrib] at h
  exact h.trans (add_le_of_nonpos_left (nonexpanding x y w hw hs))

/-- A fresh vertex i whose incident arrows all point OUT cannot be lost
on their first firings. An unreported interval has no reactivation. -/
def strike [DecidableEq V] (x : V → Bool) (a : V × V) :=
  fun i => if i = a.2 && x a.1 then false else x i

omit [Fintype V] in
theorem protected_vertex [DecidableEq V] (v : V) (x : V → Bool)
    (edges : List (V × V)) (h : ∀ a ∈ edges, a.2 ≠ v) :
    edges.foldl strike x v = x v := by
  induction edges generalizing x with
  | nil => rfl
  | cons a es ih =>
    rw [List.foldl_cons,ih _ (fun b hb => h b (by simp [hb]))]
    simp [strike,Ne.symm (h a (by simp))]


/-- Convert a variance upper bound into a bound on mean absolute error.
b is any positive scale. The pointwise square certificate is averaged. -/
theorem absolute_error (p r : V → ℝ) {b : ℝ} (hb : 0 < b)
    (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (var : ∑ i, p i * (r i)^2 ≤ b^2) :
    ∑ i, p i * |r i| ≤ b := by
  have cert : 2*b*(∑ i, p i * |r i|) ≤
      (∑ i, p i * (r i)^2) + (∑ i, p i)*b^2 := by
    rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h := mul_nonneg (hp i) (sq_nonneg (|r i|-b))
    rw [sub_sq,sq_abs] at h
    linarith
  rw [total] at cert
  apply le_of_mul_le_mul_left _ (show 0 < 2*b by positivity)
  linarith

/-- If all off-diagonal covariances are non-positive, a sum of
Bernoulli indicators has variance at most N/4. -/
theorem protected_variance [DecidableEq V] (cov : V → V → ℝ)
    (hd : ∀ i, cov i i ≤ 1/4) (ho : ∀ i j, i ≠ j → cov i j ≤ 0) :
    (∑ i, ∑ j, cov i j) ≤ (Fintype.card V : ℝ)/4 := by
  have b : (∑ i, ∑ j, cov i j) ≤
      ∑ i : V, ∑ j : V, (if i=j then (1/4:ℝ) else 0) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    split
    · subst j; exact hd i
    · exact ho i j (by assumption)
  apply b.trans
  simp
  linarith

/-- Exponential survival is one-Lipschitz in nonnegative exposure. -/
theorem quiet_lipschitz {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |exp (-x) - exp (-y)| ≤ |x-y| := by
  have bound : ∀ u v : ℝ, 0 ≤ u → exp (-u) - exp (-v) ≤ |u-v| := by
    intro u v hu
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (u-v))
      (Real.exp_pos (-u)).le
    rw [← Real.exp_add,show u-v+-u = -v by ring] at h
    have k : (v-u)*exp (-u) ≤ |u-v| := by
      apply le_trans (mul_le_mul_of_nonneg_right (show v-u ≤ |u-v| by
        rw [abs_sub_comm]; exact le_abs_self _) (Real.exp_pos _).le)
      exact mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (by linarith))
    linarith
  rw [abs_le]
  have hl := bound y x hy
  rw [abs_sub_comm y x] at hl
  exact ⟨by linarith,bound x y hx⟩

/-- A positive protected fraction p gives an exponential upper envelope
plus sampling error. Conditional survival f i must respect that floor
on activity for every edge orientation i. -/
theorem exponential_cap (w z f : V → ℝ) {p t ε : ℝ}
    (hp : 0 ≤ p) (ht : 0 ≤ t) (hz : ∀ i, 0 ≤ z i)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (h : ∀ i, f i ≤ exp (-(t*z i))) (he : ∑ i, w i*|z i-p| ≤ ε) :
    (∑ i, w i*f i) ≤ exp (-(t*p)) + t*ε := by
  calc
    _ ≤ ∑ i, w i*(exp (-(t*p)) + t*|z i-p|) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      have h1 := (le_abs_self _).trans
        (quiet_lipschitz (mul_nonneg ht (hz i)) (mul_nonneg ht hp))
      rw [← mul_sub,abs_mul,abs_of_nonneg ht] at h1
      linarith [h i]
    _ = (∑ i, w i)*exp (-(t*p)) + t*(∑ i, w i*|z i-p|) := by
      rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by
      rw [hs,one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he ht)


/-- A fixed positive density of protected units excludes the Lomax
survival at some fixed (possibly very late) time. -/
theorem finite_degree_obstruction {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    ∃ t : ℝ, 0 < t ∧ exp (-(a*t*p)) < exp (-a*log (1+t)) := by
  let u := 2/p + 1
  have hu : 1 < u := by unfold u; linarith [show 0 < 2/p by positivity]
  have hu0 : 0 < u := by linarith
  have hpu : p*u = 2+p := by unfold u; field_simp
  refine ⟨u^2-1, by nlinarith, ?_⟩
  rw [show 1+(u^2-1)=u^2 by ring,Real.log_pow]
  have hl := Real.log_le_sub_one_of_pos hu0
  have ht : 2*log u < (u^2-1)*p := by
    have h1 : 2 < (u+1)*p := by linarith
    nlinarith [mul_lt_mul_of_pos_right h1 (show 0 < u-1 by linarith)]
  norm_num
  linarith [mul_lt_mul_of_pos_left ht ha]

/-- Differential Hamming comparison integrated over a fixed window. -/
theorem control {D v : ℝ → ℝ} {t b : ℝ} (ht : 0 ≤ t)
    (init : D 0 = 0)
    (der : ∀ u ∈ Icc 0 t, HasDerivAt D (v u) u)
    (bound : ∀ u ∈ Icc 0 t, v u ≤ b) : D t ≤ b*t := by
  rcases ht.eq_or_lt with e|e
  · rw [← e,init,mul_zero]
  obtain ⟨u,hu,hs⟩ := exists_hasDerivAt_eq_slope D v e
    (fun w hw => (der w hw).continuousAt.continuousWithinAt)
    (fun w hw => der w (Ioo_subset_Icc_self hw))
  rw [init,sub_zero,sub_zero] at hs
  exact (div_le_iff₀ e).mp (hs ▸ bound u (Ioo_subset_Icc_self hu))

/-- For k independent Bernoulli neighbours a row mean has variance
q(1-q)/k. The same bound works with sum of squared weights = 1/k. -/
theorem local_variance {q k : ℝ} (hk : 0 < k) :
    q*(1-q)/k ≤ (1/(2*Real.sqrt k))^2 := by
  rw [div_pow,mul_pow,Real.sq_sqrt hk.le]
  field_simp
  nlinarith [sq_nonneg (2*q-1)]

/-- Pass from the two comparison errors to an upper bound on the
mismatch probability for rate-a proposal clocks. -/
theorem first_clock {a T b e mismatch : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ T)
    (hb : 0 ≤ b) {err : ℝ → ℝ}
    (h : ∀ u ∈ Icc 0 T, err u ≤ b*u+e)
    (split : mismatch ≤ a*T*(⨆ u : Icc (0:ℝ) T, err u)) :
    mismatch ≤ a*T*(b*T+e) := by
  have : Nonempty (Icc (0:ℝ) T) := ⟨⟨0,le_rfl,ht⟩⟩
  apply split.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg ha ht)
  apply ciSup_le
  intro u
  exact (h u u.2).trans (add_le_add (mul_le_mul_of_nonneg_left u.2.2 hb) le_rfl)

/-- In the ring each extreme of an unwrapped notified interval can move
at most k/2 nodes in a crossing, with at most k/2 active senders on
that side. This is a deliberately loose width bound. -/
theorem ring_front {k left right : ℝ} (hk : 0 < k)
    (hl : left ≤ k/2) (hr : right ≤ k/2) :
    (left+right)*(k/2) ≤ k^2/2 := by
  nlinarith [mul_le_mul_of_nonneg_right (show left+right ≤ k by linarith) hk.le]

/-- The per-link rate 1/k costs another factor k in path time.
T is the physical time to reach the last vertex. -/
theorem cube_moment {k t : ℝ} (hk : 0 < k) :
    t ≤ 2*k*(2*k*log 2 + (exp (t/(2*k))/exp (2*k*log 2)-1)) := by
  have h := Real.add_one_le_exp (t/(2*k)-2*k*log 2)
  rw [Real.exp_sub] at h
  rw [mul_comm (2*k) (_+_)]
  apply (div_le_iff₀ (by positivity : 0 < 2*k)).mp
  linarith

/-- Extra discrepancies introduced by one recovery wave before all
nodes are informed. The expected fraction still quiet after full
dissemination is at most c U. -/
theorem cube_reset {U c T a k D split : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 ≤ T)
    (time : U ≤ 4*k^2*log 2) (loss : D ≤ c*U)
    (h : split ≤ a*(c*U)+a*T*D) :
    split ≤ 4*a*(1+T)*c*k^2*log 2 := by
  apply h.trans
  calc
    _ ≤ a*(c*U)+a*T*(c*U) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left loss (by positivity))
    _ = a*(1+T)*c*U := by ring
    _ ≤ a*(1+T)*c*(4*k^2*log 2) := mul_le_mul_of_nonneg_left time (by positivity)
    _ = _ := by ring

theorem ring_correction {a T k c n delivered split : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ T) (hn : 0 < n)
    (count : delivered ≤ k^2/2*(T/c))
    (h : split ≤ a*T*(delivered/n)) :
    split ≤ a*T^2*k^2/(2*(c*n)) := by
  apply h.trans
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right count hn.le)
    (mul_nonneg ha ht))
  ring_nf
  exact le_rfl


open Filter Topology

/-- Once the two finite probability estimates have been established,
pointwise convergence on all fixed windows is equivalent to diverging
degree. Index i enumerates the graphs. e i is the finite population
error, typically 1/(2 sqrt N). No monotonicity in the degree is needed. -/
theorem degree_criterion (k : ℕ → ℕ) (S : ℕ → ℝ → ℝ) (e : ℕ → ℝ)
    {a : ℝ} (ha : 0 < a) (he : Tendsto e atTop (𝓝 0))
    (high : ∀ i t, 0 < t →
      |S i t - exp (-a*log (1+t))| ≤
        a*t*(t*(1/(2*Real.sqrt (k i : ℝ)))+e i))
    (low : ∀ i K, k i ≤ K → ∀ t, 0 < t →
      S i t ≤ exp (-(a*t*((1/2:ℝ)^K))) + a*t*e i) :
    (∀ t, 0 < t → Tendsto (fun i => S i t) atTop (𝓝 (exp (-a*log (1+t))))) ↔
      Tendsto k atTop atTop := by
  constructor
  · intro h
    apply tendsto_atTop.2
    intro K
    obtain ⟨t, ht, gap⟩ := finite_degree_obstruction
      (show 0 < (1/2:ℝ)^K by positivity) ha
    have cap := (tendsto_const_nhds (x := exp (-(a*t*((1/2:ℝ)^K))))).add
      (he.const_mul (a*t))
    simp only [mul_zero,add_zero] at cap
    obtain ⟨m, hm, hm'⟩ := exists_between gap
    filter_upwards [cap.eventually (gt_mem_nhds hm), (h t ht).eventually (lt_mem_nhds hm')] with i hi hj
    by_contra! hk
    exact (not_lt_of_ge (low i K hk.le t ht)) (lt_trans hi hj)
  · intro hk t ht
    have sk := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hk)
    have b : Tendsto (fun i => 1/(2*Real.sqrt (k i : ℝ))) atTop (𝓝 0) := by
      simp only [one_div]
      exact (sk.const_mul_atTop (show (0:ℝ) < 2 by norm_num)).inv_tendsto_atTop
    have cap := ((b.const_mul t).add he).const_mul (a*t)
    simp only [mul_zero,add_zero] at cap
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ cap
    intro i
    rw [Real.dist_eq]
    exact high i t ht

#print axioms pair_cancellation
#print axioms shifted
#print axioms site_bound
#print axioms nonexpanding
#print axioms comparison
#print axioms protected_vertex
#print axioms absolute_error
#print axioms protected_variance
#print axioms quiet_lipschitz
#print axioms exponential_cap
#print axioms finite_degree_obstruction
#print axioms control
#print axioms local_variance
#print axioms first_clock
#print axioms ring_front
#print axioms cube_moment
#print axioms cube_reset
#print axioms ring_correction
#print axioms degree_criterion
end LocalClock
