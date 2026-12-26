import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Clock Choice, §3. Finite Gram version of the stronger matching inequality.
In the application take S = √ρ, T = √S and the real Hilbert space of Hermitian
matrices. The vectors for a decomposition are T Eᵢ T, where S Eᵢ S = Fᵢ,
and the observable vector is T O T. QuantumMatching.lean applies this result
to positive decompositions on the support, including singular states.
-/
noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace ClockMatching

variable {V I J K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype I] [Fintype J] [Fintype K] {S : V}

structure Resolution (S : V) (I : Type*) [Fintype I] where
  e : I → V
  total : ∑ i, e i = S
  positive : ∀ i j, 0 ≤ ⟪e i, e j⟫

variable (F : Resolution S I) (G : Resolution S J)

def mass (i : I) := ⟪F.e i, S⟫
def weight (i : I) (j : J) := ⟪F.e i, G.e j⟫
def moment (x : I → ℝ) := ∑ i, mass F i * (x i)^2
def estimate (x : I → ℝ) := ∑ i, x i • F.e i
def errorSq (O : V) (x : I → ℝ) := ‖O‖^2 - moment F x
def cost (x : I → ℝ) (y : J → ℝ) := ∑ i, ∑ j, weight F G i j * (x i - y j)^2

theorem row (i : I) : ∑ j, weight F G i j = mass F i := by
  simp only [weight, mass, ← inner_sum, G.total]

theorem column (j : J) : ∑ i, weight F G i j = mass G j := by
  simp only [weight, mass, ← sum_inner, F.total, real_inner_comm S]

theorem coupling (unit : ‖S‖ = 1) (pos : ∀ i j, 0 ≤ ⟪F.e i, G.e j⟫) :
    (∀ i j, 0 ≤ weight F G i j) ∧ (∑ i, ∑ j, weight F G i j) = 1 ∧
    (∀ i, ∑ j, weight F G i j = mass F i) ∧ (∀ j, ∑ i, weight F G i j = mass G j) := by
  refine ⟨pos, ?_, row F G, column F G⟩
  simp only [row, mass, ← sum_inner, F.total, real_inner_self_eq_norm_sq, unit, one_pow]

theorem cost_identity (x : I → ℝ) (y : J → ℝ) :
    cost F G x y = moment F x + moment G y - 2 * ⟪estimate F x, estimate G y⟫ := by
  have left : (∑ i, ∑ j, weight F G i j * (x i)^2) = moment F x := by
    simp only [← sum_mul, row, moment]
  have right : (∑ i, ∑ j, weight F G i j * (y j)^2) = moment G y := by
    rw [sum_comm]
    simp only [← sum_mul, column, moment]
  rw [← left, ← right, estimate, estimate, sum_inner]
  simp only [cost, inner_sum, real_inner_smul_left, real_inner_smul_right,
    mul_sum, ← sum_add_distrib, ← sum_sub_distrib, weight]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- The self-coupling is positive, so averaging estimates is contractive. -/
theorem contraction (x : I → ℝ) : ‖estimate F x‖^2 ≤ moment F x := by
  have h : 0 ≤ cost F F x x :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (F.positive i j) (sq_nonneg _)
  rw [cost_identity, real_inner_self_eq_norm_sq] at h
  linarith

def Calibrated (O : V) (x : I → ℝ) := ∀ i, ⟪F.e i, O⟫ = mass F i * x i

theorem calibration {O : V} {x : I → ℝ} (h : Calibrated F O x) :
    ⟪estimate F x, O⟫ = moment F x := by
  unfold Calibrated at h
  simp only [estimate, sum_inner, real_inner_smul_left, h, moment]
  apply sum_congr rfl
  intro i _
  ring

theorem residual {O : V} {x : I → ℝ} (h : Calibrated F O x) :
    ‖estimate F x - O‖^2 ≤ errorSq F O x := by
  rw [norm_sub_sq_real, calibration F h, errorSq]
  linarith [contraction F x]

theorem single {O : V} {x : I → ℝ} {y : J → ℝ}
    (hx : Calibrated F O x) (hy : Calibrated G O y) :
    cost F G x y ≤ errorSq F O x + errorSq G O y +
      2 * (√(errorSq F O x) * √(errorSq G O y)) := by
  have bound := real_inner_le_norm (estimate F x - O) (O - estimate G y)
  rw [norm_sub_rev O] at bound
  have h := bound.trans (mul_le_mul
    (Real.le_sqrt_of_sq_le (residual F hx)) (Real.le_sqrt_of_sq_le (residual G hy))
    (norm_nonneg _) (Real.sqrt_nonneg _))
  rw [inner_sub_left, inner_sub_right, inner_sub_right, calibration F hx,
      real_inner_comm (estimate G y) O, calibration G hy, real_inner_self_eq_norm_sq] at h
  rw [cost_identity]
  unfold errorSq at *
  linarith only [h]

/-- One coupling works for the entire finite list of observables. The right
side uses the smaller, skew-information-adjusted errors of the note. -/
theorem matching (O : K → V) (x : K → I → ℝ) (y : K → J → ℝ)
    (hx : ∀ k, Calibrated F (O k) (x k)) (hy : ∀ k, Calibrated G (O k) (y k)) :
    √(∑ k, cost F G (x k) (y k)) ≤
      √(∑ k, errorSq F (O k) (x k)) + √(∑ k, errorSq G (O k) (y k)) := by
  have a : ∀ k, 0 ≤ errorSq F (O k) (x k) := fun k => (sq_nonneg _).trans (residual F (hx k))
  have b : ∀ k, 0 ≤ errorSq G (O k) (y k) := fun k => (sq_nonneg _).trans (residual G (hy k))
  have s := sum_le_sum (s := univ) (fun k _ => single F G (hx k) (hy k))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at s
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [add_sq, Real.sq_sqrt (sum_nonneg fun k _ => a k), Real.sq_sqrt (sum_nonneg fun k _ => b k)]
  linarith only [s, Real.sum_sqrt_mul_sqrt_le univ a b]

end ClockMatching
