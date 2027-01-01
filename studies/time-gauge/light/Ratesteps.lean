import Fieldrules
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators

/- **If a weighted number of quanta were nearly sharp, the light would leave the matter alone.** `Sample` is a state without time in which single quanta have the strength `l` and the light at the matter has a fixed size. The quanta of the waves are counted with weights `w k`, and `miss` says how far this count is from being sharp. Suppose `miss` and `l` could both go to zero. Then the matter's quantity `d` would do nothing to the state, first together with a certain sum over the waves (`first`), then with the same sum after any number of turns (`onward`), then together with a single wave (`single`), and at last together with any power of the matter's own energy (`powers`). For matter that no state leaves alone this is impossible. So there is a fixed lower bound (`never_sharp`). -/
namespace Ratesteps
open Filter Topology ContinuousLinearMap Fieldrules
open scoped InnerProductSpace ComplexConjugate

variable {κ W V : Type*} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **A state without time with weak quanta**, and weights `w` for the quanta. The weight of the wave `j` is one, and no wave that acts on the matter has a larger one. -/
structure Sample (G : Rules κ W V) (f ρ : κ → ℝ) (h d : W →L[ℂ] W) (K m : ℝ) (j : κ) where
  l : ℝ
  E : ℝ
  c : ℝ
  w : κ → ℝ
  Φ : V
  l0 : 0 < l
  l1 : l ≤ 1
  one : ‖Φ‖ ≤ 1
  solves : whole G f h d (fun k => l * ρ k) E Φ = 0
  wj : w j = 1
  wk : ∀ k, ρ k ≠ 0 → |w k| ≤ 1
  few : ∀ k, l * ‖G.out k Φ‖ ≤ K
  few' : ∀ k, l * ‖G.into k Φ‖ ≤ K
  two : ∀ k i, l ^ 2 * ‖G.out i (G.out k Φ)‖ ≤ K
  two' : ∀ k i, l ^ 2 * ‖G.into i (G.out k Φ)‖ ≤ K
  low : m ≤ l * ‖G.out j Φ‖

variable {G : Rules κ W V} {f ρ : κ → ℝ} {h d : W →L[ℂ] W} {K m : ℝ} {j : κ}

variable (s : Sample G f ρ h d K m j)

/-- How far the weighted number of quanta is from the number `c`. -/
noncomputable def Sample.off : V := G.count s.w s.Φ - (s.c : ℂ) • s.Φ
noncomputable def Sample.miss : ℝ := ‖s.off‖

def Sample.b (k : κ) : ℝ := s.w k * (s.l * ρ k)
def Sample.p (i : ℕ) (k : κ) : ℝ := (-f k) ^ i * s.b k
def Sample.q (i : ℕ) (k : κ) : ℝ := -(f k) ^ i * s.b k

/-- The sum over the waves after `i` turns. -/
noncomputable def Sample.Q (i : ℕ) : V →ₗ[ℂ] V := wave G (s.p i) (s.q i)
noncomputable def Sample.A (i : ℕ) : V := G.on d (s.Q i s.Φ)

theorem Sample.b_le (k : κ) : |s.b k| ≤ s.l * |ρ k| := by
  unfold b
  by_cases r : ρ k = 0
  · simp [r]
  · rw [abs_mul, abs_mul, abs_of_pos s.l0]
    exact mul_le_of_le_one_left (mul_nonneg s.l0.le (abs_nonneg _)) (s.wk k r)

theorem Sample.next_p (i : ℕ) : (fun k => -f k * s.p i k) = s.p (i + 1) := funext fun k => by unfold p; ring
theorem Sample.next_q (i : ℕ) : (fun k => f k * s.q i k) = s.q (i + 1) := funext fun k => by unfold q; ring

theorem Sample.Q_star (i : ℕ) (u v : V) : ⟪s.Q i u, v⟫_ℂ = ((-(-1) ^ i : ℝ) : ℂ) * ⟪u, s.Q i v⟫_ℂ := by
  have e1 : (fun k => -(-1 : ℝ) ^ i * s.p i k) = s.q i := funext fun k => by
    unfold p q
    have : (-1 : ℝ) ^ i * (-f k) ^ i = f k ^ i := by rw [← mul_pow]; simp
    linear_combination (-s.b k) * this
  have e2 : (fun k => -(-1 : ℝ) ^ i * s.q i k) = s.p i := funext fun k => by
    unfold p q
    have : (-1 : ℝ) ^ i * (f k) ^ i = (-f k) ^ i := by rw [← mul_pow]; simp
    linear_combination (s.b k) * this
  have k := wave_smul G (-(-1 : ℝ) ^ i) (s.p i) (s.q i) v
  rw [e1, e2] at k
  rw [Q, wave_star, k, inner_smul_right]

theorem Sample.sign (i : ℕ) : ‖((-(-1) ^ i : ℝ) : ℂ)‖ = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_pow, abs_neg, abs_one, one_pow]

/-- The number that is left if the field and the sum change places. -/
noncomputable def Sample.left (i : ℕ) : ℝ := ∑ k, (s.l * ρ k * s.q i k - s.l * ρ k * s.p i k)
noncomputable def Sample.left' (i : ℕ) : ℝ := ∑ k, (s.p i k * s.q (i + 1) k - s.q i k * s.p (i + 1) k)

/-- A bound that holds for all samples at once. -/
noncomputable def Sample.most (f ρ : κ → ℝ) (K : ℝ) (i : ℕ) : ℝ := 2 * K * (∑ k, |f k| ^ i * |ρ k|) + 2 * (∑ k, |f k| ^ i * ρ k ^ 2) + 2 * ∑ k, |f k| ^ (2 * i + 1) * ρ k ^ 2

omit [DecidableEq κ] in
theorem Sample.most_nonneg (K0 : 0 ≤ K) (i : ℕ) : 0 ≤ most f ρ K i := by unfold most; positivity

theorem Sample.p_abs (i : ℕ) (k : κ) : |s.p i k| = |f k| ^ i * |s.b k| := by rw [p, abs_mul, abs_pow, abs_neg]
theorem Sample.q_abs (i : ℕ) (k : κ) : |s.q i k| = |f k| ^ i * |s.b k| := by rw [q, abs_mul, abs_neg, abs_pow]

theorem Sample.Q_le (i : ℕ) : ‖s.Q i s.Φ‖ ≤ most f ρ K i := by
  refine (wave_le G _ _ _).trans ?_
  have e : ∑ k, (|s.p i k| * ‖G.out k s.Φ‖ + |s.q i k| * ‖G.into k s.Φ‖) ≤ ∑ k, 2 * K * (|f k| ^ i * |ρ k|) := Finset.sum_le_sum fun k _ => by
    rw [p_abs, q_abs, mul_assoc, mul_assoc, ← mul_add]
    have a := mul_le_mul_of_nonneg_right (s.b_le k) (norm_nonneg (G.out k s.Φ))
    have a' := mul_le_mul_of_nonneg_right (s.b_le k) (norm_nonneg (G.into k s.Φ))
    have c := mul_le_mul_of_nonneg_left (s.few k) (abs_nonneg (ρ k))
    have c' := mul_le_mul_of_nonneg_left (s.few' k) (abs_nonneg (ρ k))
    have t : |s.b k| * ‖G.out k s.Φ‖ + |s.b k| * ‖G.into k s.Φ‖ ≤ 2 * K * |ρ k| := by linarith
    exact (mul_le_mul_of_nonneg_left t (by positivity)).trans_eq (by ring)
  refine e.trans ?_
  rw [← Finset.mul_sum]
  have a : 0 ≤ 2 * (∑ k, |f k| ^ i * ρ k ^ 2) + 2 * ∑ k, |f k| ^ (2 * i + 1) * ρ k ^ 2 := by positivity
  unfold most
  linarith

theorem Sample.left_le (K0 : 0 ≤ K) (i : ℕ) : |s.left i| ≤ most f ρ K i * s.l ^ 2 := by
  have e : |s.left i| ≤ ∑ k, 2 * s.l ^ 2 * (|f k| ^ i * ρ k ^ 2) := (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun k _ => by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul (s.l * ρ k), p_abs, q_abs, abs_mul, abs_of_pos s.l0]
    have l0 := s.l0.le
    have a := mul_le_mul_of_nonneg_left (s.b_le k) (by positivity : 0 ≤ 2 * (s.l * |ρ k| * |f k| ^ i))
    refine le_trans (le_of_eq (by ring)) (a.trans_eq ?_)
    rw [← sq_abs (ρ k)]
    ring
  refine e.trans ?_
  rw [← Finset.mul_sum]
  have a : 0 ≤ (2 * K * (∑ k, |f k| ^ i * |ρ k|) + 2 * ∑ k, |f k| ^ (2 * i + 1) * ρ k ^ 2) * s.l ^ 2 := by positivity
  unfold most
  linarith

theorem Sample.left'_le (K0 : 0 ≤ K) (i : ℕ) : |s.left' i| ≤ most f ρ K i * s.l ^ 2 := by
  have e : |s.left' i| ≤ ∑ k, 2 * s.l ^ 2 * (|f k| ^ (2 * i + 1) * ρ k ^ 2) := (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun k _ => by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul (s.q i k), p_abs, q_abs, p_abs, q_abs]
    have a := pow_le_pow_left₀ (abs_nonneg _) (s.b_le k) 2
    have a' := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 2 * |f k| ^ (2 * i + 1))
    refine le_trans (le_of_eq (by ring)) (a'.trans_eq ?_)
    rw [mul_pow, sq_abs]
    ring
  refine e.trans ?_
  rw [← Finset.mul_sum]
  have a : 0 ≤ (2 * K * (∑ k, |f k| ^ i * |ρ k|) + 2 * ∑ k, |f k| ^ i * ρ k ^ 2) * s.l ^ 2 := by positivity
  unfold most
  linarith

theorem Sample.whole_A (i : ℕ) : whole G f h d (fun k => s.l * ρ k) s.E (s.A i) = G.on (h * d - d * h) (s.Q i s.Φ) + s.A (i + 1) + (s.left i : ℂ) • G.on (d * d) s.Φ := by
  have k := whole_on_wave (G := G) (f := f) (h := h) (d := d) (r := fun k => s.l * ρ k) (E := s.E) d (s.p i) (s.q i) s.Φ
  have z : ∀ v, G.on (d * d - d * d) v = 0 := fun v => by rw [G.on_sub, sub_self]
  rw [s.solves, map_zero, map_zero, zero_add, next_p, next_q, z, add_zero] at k
  exact k

/-- A common bound for what the whole energy does. -/
noncomputable def Sample.works (h d : W →L[ℂ] W) (f ρ : κ → ℝ) (K : ℝ) (i : ℕ) : ℝ := ‖h * d - d * h‖ * most f ρ K i + ‖d‖ * most f ρ K (i + 1) + most f ρ K i * ‖d * d‖

omit [DecidableEq κ] [CompleteSpace W] in
theorem Sample.works_nonneg (K0 : 0 ≤ K) (i : ℕ) : 0 ≤ works h d f ρ K i := by
  have a := most_nonneg (f := f) (ρ := ρ) K0 i
  have b := most_nonneg (f := f) (ρ := ρ) K0 (i + 1)
  unfold works
  positivity

theorem Sample.A_le (i : ℕ) : ‖s.A i‖ ≤ ‖d‖ * most f ρ K i := (G.on_le _ _).trans (mul_le_mul_of_nonneg_left (s.Q_le i) (norm_nonneg _))

theorem Sample.on_one (B : W →L[ℂ] W) : ‖G.on B s.Φ‖ ≤ ‖B‖ := (G.on_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) s.one)

theorem Sample.sq_one : s.l ^ 2 ≤ 1 := pow_le_one₀ s.l0.le s.l1

theorem Sample.whole_A_le (K0 : 0 ≤ K) (i : ℕ) : ‖whole G f h d (fun k => s.l * ρ k) s.E (s.A i)‖ ≤ works h d f ρ K i := by
  rw [whole_A]
  refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ (s.A_le (i + 1))) ?_)
  · exact (G.on_le _ _).trans (mul_le_mul_of_nonneg_left (s.Q_le i) (norm_nonneg _))
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul ((s.left_le K0 i).trans (mul_le_of_le_one_right (most_nonneg K0 i) s.sq_one)) (s.on_one _) (norm_nonneg _) (most_nonneg K0 i)

/-- **The first step.** The spread of the weighted number of quanta bounds what `d` and the sum over the waves do together. -/
theorem Sample.first (hh : adjoint h = h) (hd : adjoint d = d) (K0 : 0 ≤ K) : ‖s.A 0‖ ^ 2 ≤ works h d f ρ K 0 * s.miss := by
  have e : whole G f h d (fun k => s.l * ρ k) s.E s.off = s.A 0 := by
    rw [off, map_sub, map_smul, whole_count, s.solves, map_zero, smul_zero, sub_zero, zero_add, A, Q]
    congr 3
    · funext k; simp [p, b]
    · funext k; simp [q, b]
  have k : ((‖s.A 0‖ ^ 2 : ℝ) : ℂ) = ⟪whole G f h d (fun k => s.l * ρ k) s.E (s.A 0), s.off⟫_ℂ := by
    rw [whole_sym hh hd, e, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have n := congrArg norm k
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at n
  rw [n]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (s.whole_A_le K0 0) (norm_nonneg _))

/-- Two sums over the waves can be moved past each other to the other side. -/
theorem Sample.across (e : W →L[ℂ] W) (i : ℕ) : ‖⟪s.A (i + 1), G.on e (s.Q i s.Φ)⟫_ℂ‖ ≤ ‖s.A i‖ * ‖G.on e (s.Q (i + 1) s.Φ)‖ + |s.left' i| * (‖d‖ * ‖e‖) := by
  have mv : ∀ B i, G.on B (s.Q i s.Φ) = s.Q i (G.on B s.Φ) := fun B i => on_wave G B _ _ _
  have back : ∀ i u v, ⟪u, s.Q i v⟫_ℂ = ((-(-1) ^ i : ℝ) : ℂ) * ⟪s.Q i u, v⟫_ℂ := fun i u v => by
    have k := s.Q_star i v u
    rw [← inner_conj_symm, k, map_mul, Complex.conj_ofReal, inner_conj_symm]
  have sw : s.Q i (s.Q (i + 1) (G.on d s.Φ)) = s.Q (i + 1) (s.Q i (G.on d s.Φ)) + (s.left' i : ℂ) • G.on d s.Φ := wave_wave G _ _ _ _ _
  rw [A, mv, mv, back, sw, inner_add_left, s.Q_star, inner_smul_left, Complex.conj_ofReal, norm_mul, sign, one_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, sign, one_mul, ← mv, ← mv]
    exact norm_inner_le_norm _ _
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul (s.on_one _) (s.on_one _) (norm_nonneg _) (norm_nonneg _))) (abs_nonneg _)

/-- **The next step.** If `d` and the sum do little together, they also do little together after one more turn. -/
theorem Sample.onward (hh : adjoint h = h) (hd : adjoint d = d) (K0 : 0 ≤ K) (i : ℕ) : ∃ C, 0 ≤ C ∧ ∀ s : Sample G f ρ h d K m j, ‖s.A (i + 1)‖ ^ 2 ≤ C * (‖s.A i‖ + s.l) := by
  have M0 := most_nonneg (f := f) (ρ := ρ) K0 i
  have M1 := most_nonneg (f := f) (ρ := ρ) K0 (i + 1)
  have W1 := works_nonneg (h := h) (d := d) (f := f) (ρ := ρ) K0 (i + 1)
  refine ⟨works h d f ρ K (i + 1) + ‖h * d - d * h‖ * most f ρ K (i + 1) + most f ρ K i * (‖d‖ * ‖h * d - d * h‖) + most f ρ K i * (‖d‖ * most f ρ K (i + 1) * ‖d * d‖), by positivity, fun s => ?_⟩
  have e : s.A (i + 1) = whole G f h d (fun k => s.l * ρ k) s.E (s.A i) - G.on (h * d - d * h) (s.Q i s.Φ) - (s.left i : ℂ) • G.on (d * d) s.Φ := by rw [whole_A]; abel
  have k : ((‖s.A (i + 1)‖ ^ 2 : ℝ) : ℂ) = ⟪whole G f h d (fun k => s.l * ρ k) s.E (s.A (i + 1)), s.A i⟫_ℂ - ⟪s.A (i + 1), G.on (h * d - d * h) (s.Q i s.Φ)⟫_ℂ - (s.left i : ℂ) * ⟪s.A (i + 1), G.on (d * d) s.Φ⟫_ℂ := by
    rw [whole_sym hh hd, ← inner_smul_right, ← inner_sub_right, ← inner_sub_right, ← e, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have n := congrArg norm k
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at n
  have t1 : ‖⟪whole G f h d (fun k => s.l * ρ k) s.E (s.A (i + 1)), s.A i⟫_ℂ‖ ≤ works h d f ρ K (i + 1) * ‖s.A i‖ := (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (s.whole_A_le K0 _) (norm_nonneg _))
  have l2 : s.l ^ 2 ≤ s.l := by nlinarith [s.l0, s.l1]
  have t2 := s.across (h * d - d * h) i
  have t2a : ‖s.A i‖ * ‖G.on (h * d - d * h) (s.Q (i + 1) s.Φ)‖ ≤ ‖s.A i‖ * (‖h * d - d * h‖ * most f ρ K (i + 1)) := mul_le_mul_of_nonneg_left ((G.on_le _ _).trans (mul_le_mul_of_nonneg_left (s.Q_le _) (norm_nonneg _))) (norm_nonneg _)
  have t2b : |s.left' i| * (‖d‖ * ‖h * d - d * h‖) ≤ most f ρ K i * s.l * (‖d‖ * ‖h * d - d * h‖) := mul_le_mul_of_nonneg_right ((s.left'_le K0 i).trans (mul_le_mul_of_nonneg_left l2 M0)) (by positivity)
  have t3 : ‖(s.left i : ℂ) * ⟪s.A (i + 1), G.on (d * d) s.Φ⟫_ℂ‖ ≤ most f ρ K i * s.l * (‖d‖ * most f ρ K (i + 1) * ‖d * d‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul ((s.left_le K0 i).trans (mul_le_mul_of_nonneg_left l2 M0)) ((norm_inner_le_norm _ _).trans (mul_le_mul (s.A_le _) (s.on_one _) (norm_nonneg _) (by positivity))) (norm_nonneg _) (mul_nonneg M0 s.l0.le)
  rw [n]
  have tot := (norm_sub_le (⟪whole G f h d (fun k => s.l * ρ k) s.E (s.A (i + 1)), s.A i⟫_ℂ - ⟪s.A (i + 1), G.on (h * d - d * h) (s.Q i s.Φ)⟫_ℂ) ((s.left i : ℂ) * ⟪s.A (i + 1), G.on (d * d) s.Φ⟫_ℂ)).trans (add_le_add_right (norm_sub_le _ _) _)
  have a0 := norm_nonneg (s.A i)
  have l0 := s.l0.le
  have r1 : 0 ≤ works h d f ρ K (i + 1) * s.l := mul_nonneg W1 l0
  have r2 : 0 ≤ ‖h * d - d * h‖ * most f ρ K (i + 1) * s.l := by positivity
  have r3 : 0 ≤ most f ρ K i * (‖d‖ * ‖h * d - d * h‖) * ‖s.A i‖ := by positivity
  have r4 : 0 ≤ most f ρ K i * (‖d‖ * most f ρ K (i + 1) * ‖d * d‖) * ‖s.A i‖ := by positivity
  linarith

/-- All samples in which `miss` and the strength of single quanta are small. -/
def Sample.near (G : Rules κ W V) (f ρ : κ → ℝ) (h d : W →L[ℂ] W) (K m : ℝ) (j : κ) : Filter (Sample G f ρ h d K m j) := comap (fun s => s.l + s.miss) (𝓝 0)

theorem Sample.near_l : Tendsto (fun s : Sample G f ρ h d K m j => s.l) (near G f ρ h d K m j) (𝓝 0) :=
  squeeze_zero (fun s => s.l0.le) (fun _ => le_add_of_nonneg_right (norm_nonneg _)) tendsto_comap

theorem Sample.near_miss : Tendsto (fun s : Sample G f ρ h d K m j => s.miss) (near G f ρ h d K m j) (𝓝 0) :=
  squeeze_zero (fun _ => norm_nonneg _) (fun s => le_add_of_nonneg_left s.l0.le) tendsto_comap

/-- A size whose square is small is small. -/
theorem Sample.small_of_sq {I : Type*} {F : Filter I} {x y : I → ℝ} {C : ℝ} (x0 : ∀ i, 0 ≤ x i) (le : ∀ i, x i ^ 2 ≤ C * y i) (hy : Tendsto y F (𝓝 0)) : Tendsto x F (𝓝 0) := by
  have a : Tendsto (fun i => x i ^ 2) F (𝓝 0) := squeeze_zero (fun _ => sq_nonneg _) le (by simpa using hy.const_mul C)
  have b := a.sqrt
  rw [Real.sqrt_zero] at b
  exact b.congr fun i => Real.sqrt_sq (x0 i)

/-- **After any number of turns** `d` and the sum over the waves do little together. -/
theorem Sample.all_turns (hh : adjoint h = h) (hd : adjoint d = d) (K0 : 0 ≤ K) (i : ℕ) : Tendsto (fun s : Sample G f ρ h d K m j => ‖s.A i‖) (near G f ρ h d K m j) (𝓝 0) := by
  induction i with
  | zero => exact small_of_sq (fun _ => norm_nonneg _) (fun s => s.first hh hd K0) near_miss
  | succ i ih =>
    obtain ⟨C, -, le⟩ := onward (G := G) (f := f) (ρ := ρ) (m := m) (j := j) hh hd K0 i
    exact small_of_sq (fun _ => norm_nonneg _) le (by simpa using ih.add near_l)

/-- The state after one quantum has been taken out of the wave `j`. -/
noncomputable def Sample.v : V := (s.l : ℂ) • G.out j s.Φ

theorem Sample.v_norm : ‖s.v‖ = s.l * ‖G.out j s.Φ‖ := by rw [v, norm_smul, Complex.norm_real, Real.norm_of_nonneg s.l0.le]

omit [DecidableEq κ] in
/-- There is a polynomial that is one for the wave `j` and zero for the others, and zero for all quanta that are put in. -/
theorem Sample.picks (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (j : κ) : ∃ P : Polynomial ℝ, P.eval (-f j) = 1 ∧ (∀ k, k ≠ j → P.eval (-f k) = 0) ∧ ∀ k, P.eval (f k) = 0 := by
  classical
  let P : Polynomial ℝ := (∏ k, (Polynomial.X - Polynomial.C (f k))) * ∏ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (f k))
  have at_ : ∀ x, P.eval x = (∏ k, (x - f k)) * ∏ k ∈ Finset.univ.erase j, (x + f k) := fun x => by
    simp only [P, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  have ne : P.eval (-f j) ≠ 0 := by
    rw [at_]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => ?_) (Finset.prod_ne_zero_iff.mpr fun k hk => ?_)
    · have := pos k
      have := pos j
      linarith
    · have := diff k j (Finset.ne_of_mem_erase hk)
      intro z
      exact this (by linarith)
  refine ⟨Polynomial.C (P.eval (-f j))⁻¹ * P, ?_, fun k hk => ?_, fun k => ?_⟩
  · rw [Polynomial.eval_mul, Polynomial.eval_C, inv_mul_cancel₀ ne]
  · rw [Polynomial.eval_mul, at_ (-f k), Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩) (by ring : -f k + f k = 0), mul_zero, mul_zero]
  · rw [Polynomial.eval_mul, at_ (f k), Finset.prod_eq_zero (Finset.mem_univ k) (by ring : f k - f k = 0), zero_mul, mul_zero]

/-- A sum of turned sums over the waves is one wave alone. -/
theorem Sample.sum_turns {P : Polynomial ℝ} (one : P.eval (-f j) = 1) (zero : ∀ k, k ≠ j → P.eval (-f k) = 0) (none : ∀ k, P.eval (f k) = 0) : ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ℂ) • s.A i = (ρ j : ℂ) • G.on d s.v := by
  have each : ∀ i, (P.coeff i : ℂ) • s.A i = G.on d (wave G (fun k => P.coeff i * s.p i k) (fun k => P.coeff i * s.q i k) s.Φ) := fun i => by rw [wave_smul, map_smul]; rfl
  have many : ∀ N : Finset ℕ, ∑ i ∈ N, wave G (fun k => P.coeff i * s.p i k) (fun k => P.coeff i * s.q i k) s.Φ = wave G (fun k => ∑ i ∈ N, P.coeff i * s.p i k) (fun k => ∑ i ∈ N, P.coeff i * s.q i k) s.Φ := fun N => by
    classical
    induction N using Finset.induction_on with
    | empty => simp [wave_at]
    | insert i N hi ih => simp only [Finset.sum_insert hi]; rw [ih, ← wave_add]
  have ep : (fun k => ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * s.p i k) = fun k => if k = j then s.l * ρ j else 0 := funext fun k => by
    have e : ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * s.p i k = P.eval (-f k) * s.b k := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by unfold p; ring
    rw [e]
    by_cases kj : k = j
    · subst kj
      rw [if_pos rfl, one, one_mul, b, s.wj, one_mul]
    · rw [if_neg kj, zero k kj, zero_mul]
  have eq : (fun k => ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * s.q i k) = fun _ => 0 := funext fun k => by
    have e : ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * s.q i k = -(P.eval (f k) * s.b k) := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by unfold q; ring
    rw [e, none, zero_mul, neg_zero]
  rw [Finset.sum_congr rfl fun i _ => each i, ← map_sum, many, ep, eq, wave_one, v, map_smul, map_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- **One wave alone.** With one quantum taken out of the wave `j`, the quantity `d` does little. -/
theorem Sample.single (hh : adjoint h = h) (hd : adjoint d = d) (K0 : 0 ≤ K) (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (rj : ρ j ≠ 0) : Tendsto (fun s : Sample G f ρ h d K m j => ‖G.on d s.v‖) (near G f ρ h d K m j) (𝓝 0) := by
  obtain ⟨P, one, zero, none⟩ := picks pos diff j
  have t : Tendsto (fun s : Sample G f ρ h d K m j => |ρ j|⁻¹ * ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * ‖s.A i‖) (near G f ρ h d K m j) (𝓝 0) := by
    have := (tendsto_finset_sum (Finset.range (P.natDegree + 1)) fun i _ => (all_turns (G := G) (f := f) (ρ := ρ) (m := m) (j := j) hh hd K0 i).const_mul |P.coeff i|).const_mul |ρ j|⁻¹
    simpa using this
  refine squeeze_zero (fun s => norm_nonneg _) (fun s => ?_) t
  rw [inv_mul_eq_div, le_div_iff₀ (abs_pos.mpr rj)]
  have n := congrArg norm (s.sum_turns one zero none)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs] at n
  rw [mul_comm, ← n]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_smul _ _).le.trans (le_of_eq ?_))
  rw [Complex.norm_real, Real.norm_eq_abs]

/-- The energy of what is left after one quantum has been taken out. -/
theorem Sample.whole_v : whole G f h d (fun k => s.l * ρ k) s.E s.v = -(f j : ℂ) • s.v - ((s.l ^ 2 * ρ j : ℝ) : ℂ) • G.on d s.Φ := by
  rw [v, map_smul, whole_out, s.solves, map_zero, zero_sub]
  push_cast
  module

theorem Sample.v_le : ‖s.v‖ ≤ K := s.v_norm.trans_le (s.few j)

theorem Sample.whole_v_le : ‖whole G f h d (fun k => s.l * ρ k) s.E s.v‖ ≤ |f j| * K + |ρ j| * ‖d‖ := by
  rw [whole_v]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left s.v_le (abs_nonneg _)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) s.sq_one) (s.on_one _) (norm_nonneg _) (abs_nonneg _)

/-- The field of the light at the matter, for the state `v`, has a fixed bound. -/
theorem Sample.field_v : ‖wave G (fun k => s.l * ρ k) (fun k => s.l * ρ k) s.v‖ ≤ 2 * K * ∑ k, |ρ k| := by
  refine (wave_le G _ _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have l0 := s.l0.le
  have n : ∀ x : V, ‖(s.l : ℂ) • x‖ = s.l * ‖x‖ := fun x => by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg l0]
  rw [v, map_smul, map_smul, n, n, abs_mul, abs_of_nonneg l0]
  have a := mul_le_mul_of_nonneg_left (s.two j k) (abs_nonneg (ρ k))
  have a' := mul_le_mul_of_nonneg_left (s.two' j k) (abs_nonneg (ρ k))
  linarith

/-- The quantity `d` after `i` times the energy of the matter. -/
def Sample.D (h d : W →L[ℂ] W) (i : ℕ) : W →L[ℂ] W := d * h ^ i

/-- A common bound for what the whole energy does to `D i` and `v`. -/
noncomputable def Sample.pays (h d : W →L[ℂ] W) (f ρ : κ → ℝ) (K : ℝ) (j : κ) (i : ℕ) : ℝ := ‖D h d i‖ * (|f j| * K + |ρ j| * ‖d‖) + ‖h * D h d i - D h d i * h‖ * K + ‖d * D h d i - D h d i * d‖ * (2 * K * ∑ k, |ρ k|)

theorem Sample.whole_D_le (i : ℕ) : ‖whole G f h d (fun k => s.l * ρ k) s.E (G.on (D h d i) s.v)‖ ≤ pays h d f ρ K j i := by
  rw [whole_on]
  exact norm_add₃_le.trans (add_le_add (add_le_add ((G.on_le _ _).trans (mul_le_mul_of_nonneg_left s.whole_v_le (norm_nonneg _))) ((G.on_le _ _).trans (mul_le_mul_of_nonneg_left s.v_le (norm_nonneg _)))) ((G.on_le _ _).trans (mul_le_mul_of_nonneg_left s.field_v (norm_nonneg _))))

/-- **One more power of the matter's own energy.** -/
theorem Sample.more_energy (hh : adjoint h = h) (hd : adjoint d = d) (K0 : 0 ≤ K) (i : ℕ) : ∃ C, 0 ≤ C ∧ ∀ s : Sample G f ρ h d K m j, ‖G.on (D h d (i + 1)) s.v‖ ^ 2 ≤ C * (‖G.on (D h d i) s.v‖ + ‖G.on d s.v‖ + s.l) := by
  have P0 : 0 ≤ pays h d f ρ K j (i + 1) := by unfold pays; positivity
  set Y := ‖D h d (i + 1)‖ * K with hY
  have Y0 : 0 ≤ Y := by positivity
  set Z := ‖D h d (i + 1)‖ * (2 * K * ∑ k, |ρ k|) with hZ
  have Z0 : 0 ≤ Z := by positivity
  refine ⟨Y * ‖h‖ + Y * |f j| + Y * (‖D h d i‖ * (|ρ j| * ‖d‖)) + Z * (‖d‖ + ‖D h d i‖) + pays h d f ρ K j (i + 1), by positivity, fun s => ?_⟩
  set y := G.on (D h d (i + 1)) s.v with hy
  set F := wave G (fun k => s.l * ρ k) (fun k => s.l * ρ k) with hF
  set t := ‖G.on (D h d i) s.v‖ with ht
  have power : D h d i * h = D h d (i + 1) := by rw [D, D, pow_succ, mul_assoc]
  have yn : ‖y‖ ≤ Y := (G.on_le _ _).trans (mul_le_mul_of_nonneg_left s.v_le (norm_nonneg _))
  have e : y = G.on h (G.on (D h d i) s.v) - (f j : ℂ) • G.on (D h d i) s.v - ((s.l ^ 2 * ρ j : ℝ) : ℂ) • G.on (D h d i) (G.on d s.Φ) + F (G.on (d * D h d i - D h d i * d) s.v) - whole G f h d (fun k => s.l * ρ k) s.E (G.on (D h d i) s.v) := by
    rw [whole_on, whole_v, G.on_sub (h * D h d i), G.on_mul h, power, map_sub, map_smul, map_smul, ← on_wave]
    module
  have k : ((‖y‖ ^ 2 : ℝ) : ℂ) = ⟪y, G.on h (G.on (D h d i) s.v)⟫_ℂ - (f j : ℂ) * ⟪y, G.on (D h d i) s.v⟫_ℂ - ((s.l ^ 2 * ρ j : ℝ) : ℂ) * ⟪y, G.on (D h d i) (G.on d s.Φ)⟫_ℂ + ⟪F y, G.on (d * D h d i - D h d i * d) s.v⟫_ℂ - ⟪whole G f h d (fun k => s.l * ρ k) s.E y, G.on (D h d i) s.v⟫_ℂ := by
    rw [whole_sym hh hd, hF, wave_star, ← hF, ← inner_smul_right, ← inner_smul_right, ← inner_sub_right, ← inner_sub_right, ← inner_add_right, ← inner_sub_right, ← e, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have n := congrArg norm k
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at n
  rw [n]
  have l0 := s.l0.le
  have l2 : s.l ^ 2 ≤ s.l := by nlinarith [s.l0, s.l1]
  have t0 : 0 ≤ t := norm_nonneg _
  have u0 : 0 ≤ ‖G.on d s.v‖ := norm_nonneg _
  have b1 : ‖⟪y, G.on h (G.on (D h d i) s.v)⟫_ℂ‖ ≤ Y * ‖h‖ * t := (norm_inner_le_norm _ _).trans ((mul_le_mul yn (G.on_le _ _) (norm_nonneg _) Y0).trans_eq (by ring))
  have b2 : ‖(f j : ℂ) * ⟪y, G.on (D h d i) s.v⟫_ℂ‖ ≤ Y * |f j| * t := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right yn t0)) (abs_nonneg _)).trans_eq (by ring)
  have b3 : ‖((s.l ^ 2 * ρ j : ℝ) : ℂ) * ⟪y, G.on (D h d i) (G.on d s.Φ)⟫_ℂ‖ ≤ Y * (‖D h d i‖ * (|ρ j| * ‖d‖)) * s.l := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have a : ‖⟪y, G.on (D h d i) (G.on d s.Φ)⟫_ℂ‖ ≤ Y * (‖D h d i‖ * ‖d‖) := (norm_inner_le_norm _ _).trans (mul_le_mul yn ((G.on_le _ _).trans (mul_le_mul_of_nonneg_left (s.on_one d) (norm_nonneg _))) (norm_nonneg _) Y0)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right l2 (abs_nonneg _)) a (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have b4 : ‖⟪F y, G.on (d * D h d i - D h d i * d) s.v⟫_ℂ‖ ≤ Z * (‖d‖ * t + ‖D h d i‖ * ‖G.on d s.v‖) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) Z0)
    · rw [hF, hy, ← on_wave]
      exact (G.on_le _ _).trans (mul_le_mul_of_nonneg_left s.field_v (norm_nonneg _))
    · rw [G.on_sub, G.on_mul, G.on_mul]
      exact (norm_sub_le _ _).trans (add_le_add (G.on_le _ _) (G.on_le _ _))
  have b5 : ‖⟪whole G f h d (fun k => s.l * ρ k) s.E y, G.on (D h d i) s.v⟫_ℂ‖ ≤ pays h d f ρ K j (i + 1) * t := (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (s.whole_D_le (i + 1)) t0)
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add b1 b2)) b3)) b4)) b5).trans ?_
  have c1 : 0 ≤ (Y * ‖h‖ + Y * |f j|) * (‖G.on d s.v‖ + s.l) := by positivity
  have c2 : 0 ≤ Y * (‖D h d i‖ * (|ρ j| * ‖d‖)) * (t + ‖G.on d s.v‖) := by positivity
  have c3 : 0 ≤ Z * (‖d‖ * (‖G.on d s.v‖ + s.l) + ‖D h d i‖ * (t + s.l)) := by positivity
  have c4 : 0 ≤ pays h d f ρ K j (i + 1) * (‖G.on d s.v‖ + s.l) := by positivity
  linarith

/-- **With any power of the matter's own energy**, `d` does little to the state `v`. -/
theorem Sample.powers (hh : adjoint h = h) (hd : adjoint d = d) (K0 : 0 ≤ K) (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (rj : ρ j ≠ 0) (i : ℕ) : Tendsto (fun s : Sample G f ρ h d K m j => ‖G.on (D h d i) s.v‖) (near G f ρ h d K m j) (𝓝 0) := by
  have zero := single (G := G) (f := f) (ρ := ρ) (m := m) (j := j) hh hd K0 pos diff rj
  induction i with
  | zero => simpa only [D, pow_zero, mul_one] using zero
  | succ i ih =>
    obtain ⟨C, -, le⟩ := more_energy (G := G) (f := f) (ρ := ρ) (m := m) (j := j) hh hd K0 i
    exact small_of_sq (fun _ => norm_nonneg _) le (by simpa using (ih.add zero).add near_l)


open Sample in
/-- **The numbers of quanta are never nearly sharp.** The light at the matter has a fixed size `m`, single quanta are weak, and `d` with the powers of the matter's own energy leaves no state alone (`full`). Then there is a number `δ > 0` for all samples: the strength of single quanta or the spread of the weighted number of quanta is at least `δ / 2`. -/
theorem never_sharp (hh : adjoint h = h) (hd : adjoint d = d) (K0 : 0 ≤ K) (m0 : 0 < m) (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (rj : ρ j ≠ 0) {a : ℝ} (a0 : 0 < a) {N : ℕ} (full : ∀ v, a * ‖v‖ ≤ ∑ i ∈ Finset.range N, ‖G.on (d * h ^ i) v‖) :
    ∃ δ, 0 < δ ∧ ∀ s : Sample G f ρ h d K m j, δ ≤ s.l + s.miss := by
  have t : Tendsto (fun s : Sample G f ρ h d K m j => ∑ i ∈ Finset.range N, ‖G.on (D h d i) s.v‖) (near G f ρ h d K m j) (𝓝 0) := by
    simpa using tendsto_finset_sum (Finset.range N) fun i _ => powers (G := G) (f := f) (ρ := ρ) (m := m) (j := j) hh hd K0 pos diff rj i
  have ev := t.eventually (gt_mem_nhds (mul_pos a0 m0))
  obtain ⟨U, hU, sub⟩ := mem_comap.mp ev
  obtain ⟨δ, δ0, ball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨δ, δ0, fun s => ?_⟩
  by_contra no
  have pos' : 0 ≤ s.l + s.miss := add_nonneg s.l0.le (norm_nonneg _)
  have k : ∑ i ∈ Finset.range N, ‖G.on (D h d i) s.v‖ < a * m := sub (ball (by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg pos']; exact not_le.mp no))
  have f1 := full s.v
  have f2 := mul_le_mul_of_nonneg_left (s.low.trans_eq s.v_norm.symm) a0.le
  exact absurd (f2.trans f1) (not_le.mpr k)

#print axioms Sample.b_le
#print axioms Sample.next_p
#print axioms Sample.next_q
#print axioms Sample.Q_star
#print axioms Sample.sign
#print axioms Sample.most_nonneg
#print axioms Sample.p_abs
#print axioms Sample.q_abs
#print axioms Sample.Q_le
#print axioms Sample.left_le
#print axioms Sample.left'_le
#print axioms Sample.whole_A
#print axioms Sample.works_nonneg
#print axioms Sample.A_le
#print axioms Sample.on_one
#print axioms Sample.sq_one
#print axioms Sample.whole_A_le
#print axioms Sample.first
#print axioms Sample.across
#print axioms Sample.onward
#print axioms Sample.near_l
#print axioms Sample.near_miss
#print axioms Sample.small_of_sq
#print axioms Sample.all_turns
#print axioms Sample.v_norm
#print axioms Sample.picks
#print axioms Sample.sum_turns
#print axioms Sample.single
#print axioms Sample.whole_v
#print axioms Sample.v_le
#print axioms Sample.whole_v_le
#print axioms Sample.field_v
#print axioms Sample.whole_D_le
#print axioms Sample.more_energy
#print axioms Sample.powers
#print axioms never_sharp
end Ratesteps
