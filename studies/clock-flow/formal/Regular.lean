import ClockFlow.Rival

/-! The pole-free budget ensures existence and uniqueness, including for
all rival tables. This is a deduction from the absolute envelope. -/
noncomputable section
namespace ClockFlow.Envelope
open Finset Complex
open scoped ComplexConjugate
variable {P : Type*} [Fintype P] {r : P → ℝ} {S : Matrix P P ℝ} {x : P → ℂ}

def cost (r : P → ℝ) (S : Matrix P P ℝ) (x : P → ℂ) :=
  (∑ i, r i*sq (x i)) - pair r S x x

theorem split_profit (r : P → ℝ) (S : Matrix P P ℝ) (x : P → ℂ) :
    profit r S x = 2 * reading r x - cost r S x := by
  unfold profit reading cost pair
  simp only [mul_sub, sum_sub_distrib, mul_sum]
  have e : ∑ i, r i * (2*(x i).re) = ∑ i, 2*(r i*(x i).re) :=
    sum_congr rfl fun i _ => by ring
  rw [e]
  ring

theorem scale_cost (r : P → ℝ) (S : Matrix P P ℝ) (x : P → ℂ) (a : ℂ) :
    cost r S (a • x) = sq a * cost r S x := by
  have p (v : ℂ) : sq (a*v) = sq a * sq v := by simp [sq]; ring
  have q (v w : ℂ) : wedge (a*v) (a*w) = sq a * wedge v w := by simp [sq,wedge]; ring
  simp only [cost,pair,Pi.smul_apply,smul_eq_mul,p,q,mul_sub,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i _
    ring
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring

theorem coordinate_bound (h : Safe r) (s : Census.Signs S) (x : P → ℂ) (i : P) :
    2*r i*(x i).re ≤ limit r univ + cost r S x := by
  have e := fees h S x
  have a : 0 ≤ ∑ i, ∑ j, edgeFee r S x i j :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => edge_nonneg h s _ _ _
  rw [split_profit] at e
  have t : (∑ j, vertexFee r x j) + 2*reading r x = ∑ j, 2*r j*|(x j).re| := by
    unfold reading vertexFee
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have q := single_le_sum (f := fun j => 2*r j*|(x j).re|)
    (fun j _ => mul_nonneg (mul_nonneg zero_le_two (h.positive j).le) (abs_nonneg _)) (mem_univ i)
  have b := mul_le_mul_of_nonneg_left (le_abs_self (x i).re) (mul_nonneg zero_le_two (h.positive i).le)
  linarith

theorem strict (h : Safe r) (s : Census.Signs S) (ne : x ≠ 0) : 0 < cost r S x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  change x i ≠ 0 at hi
  have hp : 0 < sq (x i) := by
    have e := Complex.normSq_pos.mpr hi
    simpa [sq,Complex.normSq_apply,pow_two] using e
  have dn : 0 < 2*r i*sq (x i) := by have := h.positive i; positivity
  by_contra! bad
  let t := (limit r univ + 1) / (2*r i*sq (x i))
  let a := (t : ℂ) * conj (x i)
  have b := coordinate_bound h s (a • x) i
  rw [scale_cost] at b
  have e : 2*r i*((a • x) i).re = limit r univ + 1 := by
    have ht : t*(2*r i*sq (x i)) = limit r univ + 1 := div_mul_cancel₀ _ dn.ne'
    rw [← ht]
    simp [a,sq]
    ring
  rw [e] at b
  linarith [mul_nonpos_of_nonneg_of_nonpos (sq_pos a) bad]

theorem cost_nonneg (h : Safe r) (s : Census.Signs S) (x : P → ℂ) :
    0 ≤ cost r S x := by
  by_cases ne : x = 0
  · simp [ne,cost,sq,pair,wedge]
  exact (strict h s ne).le

theorem best_vector (h : Safe r) (s : Census.Signs S) (v : Responds r S x) (y : P → ℂ) :
    profit r S y ≤ reading r x := by
  have z := perturb v s (y-x)
  rw [add_sub_cancel] at z
  have b := cost_nonneg h s (y-x)
  unfold cost at b
  linarith

def operator (r : P → ℝ) (S : Matrix P P ℝ) : (P → ℂ) →ₗ[ℂ] (P → ℂ) where
  toFun y i := y i + I * ∑ j, ((r j*S i j : ℝ) : ℂ)*y j
  map_add' y z := by funext i; simp [mul_add,sum_add_distrib]; ring
  map_smul' a y := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [show ∀ j, ((r j*S i j : ℝ) : ℂ)*(a*y j) =
      a*(((r j*S i j : ℝ) : ℂ)*y j) from fun j => by ring]
    rw [← mul_sum]
    ring

theorem regular (h : Safe r) (s : Census.Signs S) :
    Function.Bijective (operator r S) := by
  suffices h : Function.Injective (operator r S) from
    ⟨h,LinearMap.injective_iff_surjective.mp h⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro y e
  by_contra bad
  have eq (i : P) : y i = -(I * ∑ j, ((r j*S i j : ℝ) : ℂ)*y j) :=
    add_eq_zero_iff_eq_neg.mp (congrFun e i)
  have p : pair r S y y = ∑ i, r i * sq (y i) := by
    apply sum_congr rfl
    intro i _
    have ei : sq (y i) = dot (y i) (y i) := by simp [dot,sq,pow_two]
    rw [ei]
    conv_rhs => arg 2; arg 2; rw [eq i]
    simp only [dot,neg_re,neg_im, mul_re, mul_im, I_re, I_im, zero_mul, one_mul,
      zero_sub, ofReal_re, ofReal_im, re_sum, im_sum, add_zero, sub_zero, zero_add, neg_neg]
    simp only [mul_neg, mul_sum, mul_add, ← sum_neg_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold wedge
    ring
  exact (strict h s bad).ne (by rw [cost,p,sub_self])

theorem solvable (h : Safe r) (s : Census.Signs S) : ∃! x, Responds r S x := by
  obtain ⟨x,hx⟩ := (regular h s).2 (fun _ => 1)
  refine ⟨x,fun i => eq_sub_iff_add_eq.mpr (congrFun hx i),?_⟩
  intro y hy
  apply (regular h s).1
  rw [hx]
  exact funext fun i => eq_sub_iff_add_eq.mp (hy i)

end ClockFlow.Envelope
