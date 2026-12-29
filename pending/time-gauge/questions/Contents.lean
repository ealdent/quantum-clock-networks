import Laden
import Observed

/- A universe with a positive cosmological constant, curved space, matter, radiation, and heavy quantum fields that act on each other. All is written out. -/
namespace Contents
open Kasner MeasureTheory Filter Metric Flight Founded Drift Hubble Rescale Observed Laden
open scoped Topology

variable {X K : Type*} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]

/-- The heavy field `k` lives at the place `a k`. The fields act on each other in three ways: through a potential `U` at every place, which may depend on the distortions and the massless field there; through the slopes between linked places; and through the curvature of space. -/
noncomputable def acts (a : K → X) (U : X → (Fin 3 → ℝ) → (K → ℝ) → ℝ) (w : K → K → ℝ) (ξ : K → (Fin 2 → ℝ) → ℝ) (y : (X × Fin 5) ⊕ K → ℝ) : ℝ :=
  ∑ x, Real.exp (3 * y (Sum.inl (x, 0))) * U x ![y (Sum.inl (x, 1)), y (Sum.inl (x, 2)), y (Sum.inl (x, 3))] (fun k => y (Sum.inr k))
    + ∑ k, ∑ l, w k l * (Real.exp ((y (Sum.inl (a k, 0)) + y (Sum.inl (a l, 0))) / 2) * (y (Sum.inr k) - y (Sum.inr l)) ^ 2)
    + ∑ k, Real.exp (y (Sum.inl (a k, 0))) * (ξ k ![y (Sum.inl (a k, 1)), y (Sum.inl (a k, 2))] * y (Sum.inr k) ^ 2)

/-- One field, `n` times. -/
theorem alone (y : K → ℝ) (k : K) (n : ℕ) : ∏ l, |y l| ^ (if l = k then n else 0) = |y k| ^ n := by
  rw [Finset.prod_eq_single k (fun l _ h => by rw [if_neg h, pow_zero]) (fun h => absurd (Finset.mem_univ k) h), if_pos rfl]

theorem count (k : K) (n : ℕ) : ∑ l, (((if l = k then n else 0 : ℕ)) : ℝ) = n := by
  rw [Finset.sum_eq_single k (fun l _ h => by rw [if_neg h, Nat.cast_zero]) (fun h => absurd (Finset.mem_univ k) h), if_pos rfl]

/-- **All these are weak**, when the potential starts with the third order. -/
theorem weak (a : K → X) {U : X → (Fin 3 → ℝ) → (K → ℝ) → ℝ} {c : X → (Fin 3 → ℝ) → ℝ} (cc : ∀ x, Continuous (c x)) (third : ∀ x o φ, (∀ k, |φ k| ≤ 1) → |U x o φ| ≤ c x o * ∑ k, |φ k| ^ 3) (w : K → K → ℝ) {ξ : K → (Fin 2 → ℝ) → ℝ} (cξ : ∀ k, Continuous (ξ k)) :
    Weak (sizes X) (acts a U w ξ) := by
  have o₁ : (1 : Fin 5) ≠ 0 := by decide
  have o₂ : (2 : Fin 5) ≠ 0 := by decide
  have o₃ : (3 : Fin 5) ≠ 0 := by decide
  refine ((Weak.sum _ fun x => ?_).add (Weak.sum _ fun k => Weak.sum _ fun l => ?_)).add (Weak.sum _ fun k => ?_)
  · refine (Weak.sum Finset.univ fun k => Weak.of (Y := fun y : (X × Fin 5) ⊕ K → ℝ => Real.exp (3 * y (Sum.inl (x, 0))) * c x ![y (Sum.inl (x, 1)), y (Sum.inl (x, 2)), y (Sum.inl (x, 3))] * |y (Sum.inr k)| ^ 3)
      (C := fun y => |Real.exp (3 * y (x, 0)) * c x ![y (x, 1), y (x, 2), y (x, 3)]|) (q := 3) (Scales.grows (fun y s => ?_) ?_) (fun l => if l = k then 3 else 0) ?_ fun y _ => ?_).less fun y hy => ?_
    · simp only [up_size, up_else y s x o₁, up_else y s x o₂, up_else y s x o₃]
      rw [mul_add, Real.exp_add]
      simp only [abs_mul, Real.abs_exp]; ring
    · refine continuous_abs.comp ((Real.continuous_exp.comp (continuous_const.mul (continuous_apply _))).mul ((cc x).comp (continuous_pi fun i => ?_)))
      fin_cases i <;> exact continuous_apply _
    · rw [count]; norm_num
    · rw [alone, abs_mul, abs_pow, abs_abs]; rfl
    · rw [abs_mul, Real.abs_exp, ← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (third x _ _ hy) (Real.exp_pos _).le
  · have g : ∀ m : K, Weak (K := K) (sizes X) fun y => 2 * |w k l| * Real.exp ((y (Sum.inl (a k, 0)) + y (Sum.inl (a l, 0))) / 2) * |y (Sum.inr m)| ^ 2 := fun m => by
      refine Weak.of (C := fun y => 2 * |w k l| * Real.exp ((y (a k, 0) + y (a l, 0)) / 2)) (q := 1) (Scales.grows (fun y s => ?_) (by fun_prop)) (fun l => if l = m then 2 else 0) ?_ fun y _ => ?_
      · simp only [up_size]
        rw [show (y (a k, 0) + s + (y (a l, 0) + s)) / 2 = (y (a k, 0) + y (a l, 0)) / 2 + 1 * s by ring, Real.exp_add]; ring
      · rw [count]; norm_num
      · rw [alone, abs_of_nonneg (by positivity)]; rfl
    refine ((g k).add (g l)).less fun y _ => ?_
    rw [abs_mul, abs_mul, Real.abs_exp, abs_of_nonneg (sq_nonneg (y (Sum.inr k) - y (Sum.inr l))), sq_abs, sq_abs]
    have q : (y (Sum.inr k) - y (Sum.inr l)) ^ 2 ≤ 2 * y (Sum.inr k) ^ 2 + 2 * y (Sum.inr l) ^ 2 := by nlinarith [sq_nonneg (y (Sum.inr k) + y (Sum.inr l))]
    have := mul_le_mul_of_nonneg_left q (mul_nonneg (abs_nonneg (w k l)) (Real.exp_pos ((y (Sum.inl (a k, 0)) + y (Sum.inl (a l, 0))) / 2)).le)
    linarith
  · refine Weak.of (C := fun y => |Real.exp (y (a k, 0)) * ξ k ![y (a k, 1), y (a k, 2)]|) (q := 1) (Scales.grows (fun y s => ?_) ?_) (fun l => if l = k then 2 else 0) ?_ fun y _ => ?_
    · simp only [up_size, up_else y s (a k) o₁, up_else y s (a k) o₂]
      rw [Real.exp_add, one_mul]
      simp only [abs_mul, Real.abs_exp]; ring
    · refine continuous_abs.comp ((Real.continuous_exp.comp (continuous_apply _)).mul ((cξ k).comp (continuous_pi fun i => ?_)))
      fin_cases i <;> exact continuous_apply _
    · rw [count]; norm_num
    · rw [alone, ← mul_assoc, abs_mul, abs_pow]; rfl

omit [DecidableEq X] [DecidableEq K] in
theorem acts_cont (a : K → X) {U : X → (Fin 3 → ℝ) → (K → ℝ) → ℝ} (cU : ∀ x, Continuous fun q : (Fin 3 → ℝ) × (K → ℝ) => U x q.1 q.2) (w : K → K → ℝ) {ξ : K → (Fin 2 → ℝ) → ℝ} (cξ : ∀ k, Continuous (ξ k)) : Continuous (acts a U w ξ) := by
  refine ((continuous_finset_sum _ fun x _ => (Real.continuous_exp.comp (continuous_const.mul (continuous_apply _))).mul ((cU x).comp (Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun k => continuous_apply _)))).add (by fun_prop)).add
    (continuous_finset_sum _ fun k _ => (Real.continuous_exp.comp (continuous_apply _)).mul (((cξ k).comp (continuous_pi fun i => ?_)).mul ((continuous_apply _).pow 2)))
  · fin_cases i <;> exact continuous_apply _
  · fin_cases i <;> exact continuous_apply _

theorem light_thins {R : X → ℝ → ℝ} (cR : ∀ x, Continuous (R x)) : Grows (light R) (up (sizes X)) (-1) := by
  refine Scales.grows (fun y s => ?_) (continuous_finset_sum _ fun x _ => (Real.continuous_exp.comp (continuous_apply _).neg).mul ((cR x).comp (continuous_apply _)))
  unfold light
  simp only [up_size, up_else y s _ (show (4 : Fin 5) ≠ 0 by decide)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [neg_add, Real.exp_add, neg_one_mul]; ring

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J] {j : State (volume : Measure ((X × Fin 5) ⊕ K → ℝ)) →ₗᵢ[ℂ] J}

/-- **Time in a universe with everything that is observed, and heavy fields that act on each other**, in the time of clocks that are carried along.
    `Λ` is positive. The space at every place may be curved in any way. There is matter at rest, radiation, and a massless field. There are any finite number of heavy fields, with the masses `m k`. Each has to be heavier than `√(3 / 4 Λ)`, which is `3 / 2` times the rate at which the sizes grow. The fields act on each other through any potential that starts with the third order, through their slopes, and through the curvature of space. -/
theorem emerges [Nonempty X] (dense : DenseRange j) {Λ : ℝ} (lam : 0 < Λ) {V : X → (Fin 2 → ℝ) → ℝ} (sV : ∀ x, ContDiff ℝ 2 (V x)) (w : X → X → ℝ) {M : X → ℝ → ℝ} (sM : ∀ x, ContDiff ℝ 2 (M x)) {R : X → ℝ → ℝ} (cR : ∀ x, Continuous (R x))
    (a : K → X) {m : K → ℝ} (heavy : ∀ k, 3 / 4 * Λ < m k ^ 2) {U : X → (Fin 3 → ℝ) → (K → ℝ) → ℝ} (cU : ∀ x, Continuous fun q : (Fin 3 → ℝ) × (K → ℝ) => U x q.1 q.2) {c : X → (Fin 3 → ℝ) → ℝ} (cc : ∀ x, Continuous (c x)) (third : ∀ x o φ, (∀ k, |φ k| ≤ 1) → |U x o φ| ≤ c x o * ∑ k, |φ k| ^ 3)
    (w' : K → K → ℝ) {ξ : K → (Fin 2 → ℝ) → ℝ} (cξ : ∀ k, Continuous (ξ k)) :
    Emerges j (flux (all (fun k => (a k, (0 : Fin 5))) factor) (full (sizes X) (fun k => (a k, (0 : Fin 5))) Λ (bent V w) (dust M) (light R) m (acts a U w' ξ))) :=
  Laden.emerges dense (Observed.whole lam sV w sM cR) (by norm_num : (-1 : ℝ) < 0) (light_thins cR) _ (fun k => by simp [sizes]) (fun k => by have := heavy k; linarith) (acts_cont a cU w' cξ) (weak a cc third w' cξ)

omit [DecidableEq K] in
/-- An example: fields that act on each other with the fourth powers, as the Higgs field does. -/
theorem fourth (g : K → K → ℝ) (φ : K → ℝ) (h : ∀ k, |φ k| ≤ 1) : |∑ k, ∑ l, g k l * (φ k ^ 2 * φ l ^ 2)| ≤ (∑ k, ∑ l, |g k l|) * ∑ k, |φ k| ^ 3 := by
  have s : ∀ k, |φ k| ^ 3 ≤ ∑ k, |φ k| ^ 3 := fun k => Finset.single_le_sum (f := fun k => |φ k| ^ 3) (fun _ _ => by positivity) (Finset.mem_univ k)
  have t : ∀ k l, φ k ^ 2 * φ l ^ 2 ≤ ∑ k, |φ k| ^ 3 := fun k l => by
    rw [← sq_abs (φ k), ← sq_abs (φ l)]
    have hk := h k; have hl := h l
    have k0 := abs_nonneg (φ k); have l0 := abs_nonneg (φ l)
    rcases le_total |φ k| |φ l| with q | q
    · refine le_trans ?_ (s l)
      calc |φ k| ^ 2 * |φ l| ^ 2 ≤ |φ l| * |φ l| ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = |φ l| ^ 3 := by ring
    · refine le_trans ?_ (s k)
      calc |φ k| ^ 2 * |φ l| ^ 2 ≤ |φ k| ^ 2 * |φ k| := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = |φ k| ^ 3 := by ring
  rw [Finset.sum_mul]
  refine Finset.abs_sum_le_sum_abs _ _ |>.trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.abs_sum_le_sum_abs _ _ |>.trans (Finset.sum_le_sum fun l _ => ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ φ k ^ 2 * φ l ^ 2)]
  exact mul_le_mul_of_nonneg_left (t k l) (abs_nonneg _)

#print axioms weak
#print axioms emerges
#print axioms fourth
end Contents
