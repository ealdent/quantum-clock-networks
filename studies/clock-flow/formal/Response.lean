import ClockFlow.Profit

/-! The envelope controls the actual scalar, with no assumption of optimality.
The gradients vanish by the simultaneous linear equations themselves. -/
noncomputable section
namespace ClockFlow.Envelope
open Finset Complex
variable {P : Type*} [Fintype P] {r : P → ℝ} {S : Matrix P P ℝ} {x : P → ℂ}

def Responds (r : P → ℝ) (S : Matrix P P ℝ) (x : P → ℂ) : Prop :=
  ∀ i, x i = 1 - I * ∑ j, ((r j * S i j : ℝ) : ℂ) * x j

def reading (r : P → ℝ) (x : P → ℂ) := ∑ i, r i*(x i).re

def pair (r : P → ℝ) (S : Matrix P P ℝ) (x y : P → ℂ) :=
  ∑ i, ∑ j, r i*r j*(S i j * wedge (x i) (y j))

theorem pair_comm (s : Census.Signs S) (x y : P → ℂ) : pair r S x y = pair r S y x := by
  unfold pair
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [s.skew j i, wedge_swap (x j)]
  ring

theorem pair_add (x y : P → ℂ) (s : Census.Signs S) :
    pair r S (x+y) (x+y) = pair r S x x + pair r S y y + 2*pair r S y x := by
  have h : pair r S (x+y) (x+y) =
      (pair r S x x + pair r S x y) + (pair r S y x + pair r S y y) := by
    simp only [pair, Pi.add_apply, wedge_add, wedge_add_right, mul_add, sum_add_distrib]
    abel
  rw [h, pair_comm s x y]
  ring

theorem stationarity (v : Responds r S x) (y : P → ℂ) :
    pair r S y x = ∑ i, r i*(dot (y i) (x i) - (y i).re) := by
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [v i]
  simp only [dot, sub_re, sub_im, one_re, one_im, mul_re, mul_im, I_re, I_im, zero_mul,
    one_mul, zero_sub, ofReal_re, ofReal_im, re_sum, im_sum, add_zero, sub_zero, zero_add]
  have e : (y i).re * (1 - -(∑ j, r j * S i j * (x j).im)) +
      (y i).im * -(∑ j, r j * S i j * (x j).re) - (y i).re =
      ∑ j, r j * S i j * wedge (y i) (x j) := by
    simp only [wedge,mul_sub, sum_sub_distrib]
    simp_rw [show ∀ j, r j * S i j * ((y i).re * (x j).im) =
        (y i).re * (r j * S i j * (x j).im) from fun j => by ring,
      show ∀ j, r j * S i j * ((y i).im * (x j).re) =
        (y i).im * (r j * S i j * (x j).re) from fun j => by ring]
    rw [← mul_sum, ← mul_sum]
    ring
  rw [e, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem observed (v : Responds r S x) : profit r S x = reading r x := by
  change _ + pair r S x x = _
  rw [stationarity v, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold sq dot
  ring

theorem perturb (v : Responds r S x) (s : Census.Signs S) (y : P → ℂ) :
    profit r S (x+y) = reading r x - (∑ i, r i * sq (y i)) + pair r S y y := by
  change (∑ i, r i*(2*((x+y) i).re-sq ((x+y) i))) + pair r S (x+y) (x+y) = _
  rw [pair_add x y s, stationarity v x, stationarity v y]
  unfold reading
  rw [mul_sum]
  have a : (∑ i, r i*(2*((x+y) i).re-sq ((x+y) i))) +
      (∑ i, r i*(dot (x i) (x i) - (x i).re)) +
      (∑ i, 2*(r i*(dot (y i) (x i) - (y i).re))) =
      (∑ i, r i*(x i).re) - (∑ i, r i * sq (y i)) := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp [sq,dot]
    ring
  linear_combination a

theorem bump [DecidableEq P] (v : Responds r S x) (s : Census.Signs S) (i : P) (u : ℂ) :
    profit r S (x + Pi.single i u) = reading r x - r i*sq u := by
  have p : pair r S (Pi.single i u) (Pi.single i u) = 0 := by
    apply sum_eq_zero
    intro j _
    apply sum_eq_zero
    intro k _
    by_cases a : j = i
    · by_cases b : k = i
      · simp [a,b,s.diag]
      · simp [Pi.single_eq_of_ne b, wedge]
    · simp [Pi.single_eq_of_ne a, wedge]
  rw [perturb v s,p, add_zero, sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj,sq]
  · simp

end ClockFlow.Envelope
