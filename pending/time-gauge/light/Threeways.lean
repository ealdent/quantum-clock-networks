import Fieldrules

/- **The quantities of an atom with two levels.** All of them are made from the number one and three basic quantities, whose squares are one and which anticommute. `mix v` is the sum of the three with the real numbers `v`. The products follow from the products of the number lists (`mix_mul`). Two such quantities, taken in both orders and added, give a number (`both`). This is special to two levels, and the proof in `Lawsteps` rests on it. -/
namespace Threeways
open ContinuousLinearMap

/-- The sum of the products. -/
def dot (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- The cross product. -/
def cross (u v : Fin 3 → ℝ) : Fin 3 → ℝ := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem cross_0 (u v : Fin 3 → ℝ) : cross u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
theorem cross_1 (u v : Fin 3 → ℝ) : cross u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
theorem cross_2 (u v : Fin 3 → ℝ) : cross u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

/-- Three numbers are equal if each of them is. -/
theorem three {u v : Fin 3 → ℝ} (a : u 0 = v 0) (b : u 1 = v 1) (c : u 2 = v 2) : u = v := funext fun i => by
  fin_cases i
  · exact a
  · exact b
  · exact c

/-- What has no part along `u`, along `v` and across both is zero. -/
theorem none_left {u v w : Fin 3 → ℝ} (apart : cross u v ≠ 0) (a : dot u w = 0) (b : dot v w = 0) (c : dot (cross u v) w = 0) : w = 0 := by
  have n0 : 0 < dot (cross u v) (cross u v) := by
    by_contra no
    rw [dot] at no
    refine apart (three ?_ ?_ ?_) <;> · show _ = (0 : ℝ); nlinarith [mul_self_nonneg (cross u v 0), mul_self_nonneg (cross u v 1), mul_self_nonneg (cross u v 2)]
  have k : ∀ i, dot (cross u v) (cross u v) * w i = 0 := fun i => by
    simp only [dot, cross_0, cross_1, cross_2] at a b c ⊢
    fin_cases i
    · show _ * w 0 = 0
      linear_combination ((v 1 * (u 0 * v 1 - u 1 * v 0) - v 2 * (u 2 * v 0 - u 0 * v 2))) * a + ((u 2 * (u 2 * v 0 - u 0 * v 2) - u 1 * (u 0 * v 1 - u 1 * v 0))) * b + (u 1 * v 2 - u 2 * v 1) * c
    · show _ * w 1 = 0
      linear_combination ((v 2 * (u 1 * v 2 - u 2 * v 1) - v 0 * (u 0 * v 1 - u 1 * v 0))) * a + ((u 0 * (u 0 * v 1 - u 1 * v 0) - u 2 * (u 1 * v 2 - u 2 * v 1))) * b + (u 2 * v 0 - u 0 * v 2) * c
    · show _ * w 2 = 0
      linear_combination ((v 0 * (u 2 * v 0 - u 0 * v 2) - v 1 * (u 1 * v 2 - u 2 * v 1))) * a + ((u 1 * (u 1 * v 2 - u 2 * v 1) - u 0 * (u 2 * v 0 - u 0 * v 2))) * b + (u 0 * v 1 - u 1 * v 0) * c
  exact funext fun i => (mul_eq_zero.mp (k i)).resolve_left n0.ne'

/-- What is across every list is zero. -/
theorem none_any {w : Fin 3 → ℝ} (h : ∀ u, dot u w = 0) : w = 0 := by
  have a := h ![1, 0, 0]
  have b := h ![0, 1, 0]
  have c := h ![0, 0, 1]
  simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, zero_mul, add_zero, zero_add] at a b c
  exact three a b c

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **Three basic quantities** of something with two levels. -/
structure Ways (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] where
  s : Fin 3 → W →L[ℂ] W
  star : ∀ i, adjoint (s i) = s i
  one : ∀ i, s i * s i = 1
  next0 : s 0 * s 1 = Complex.I • s 2
  next1 : s 1 * s 2 = Complex.I • s 0
  next2 : s 2 * s 0 = Complex.I • s 1

variable (S : Ways W)

theorem Ways.back0 : S.s 1 * S.s 0 = -Complex.I • S.s 2 := by
  have := congrArg adjoint S.next0
  rwa [ContinuousLinearMap.mul_def, adjoint_comp, S.star, S.star, LinearIsometryEquiv.map_smulₛₗ, S.star, Complex.conj_I] at this

theorem Ways.back1 : S.s 2 * S.s 1 = -Complex.I • S.s 0 := by
  have := congrArg adjoint S.next1
  rwa [ContinuousLinearMap.mul_def, adjoint_comp, S.star, S.star, LinearIsometryEquiv.map_smulₛₗ, S.star, Complex.conj_I] at this

theorem Ways.back2 : S.s 0 * S.s 2 = -Complex.I • S.s 1 := by
  have := congrArg adjoint S.next2
  rwa [ContinuousLinearMap.mul_def, adjoint_comp, S.star, S.star, LinearIsometryEquiv.map_smulₛₗ, S.star, Complex.conj_I] at this

/-- The sum of the three basic quantities with the numbers `v`. -/
noncomputable def Ways.mix (v : Fin 3 → ℝ) : W →L[ℂ] W := (v 0 : ℂ) • S.s 0 + (v 1 : ℂ) • S.s 1 + (v 2 : ℂ) • S.s 2

theorem mix_star (v : Fin 3 → ℝ) : adjoint (S.mix v) = S.mix v := by
  simp only [Ways.mix, map_add, LinearIsometryEquiv.map_smulₛₗ, S.star, Complex.conj_ofReal]

theorem mix_lin (a b : ℝ) (u v : Fin 3 → ℝ) : S.mix (fun i => a * u i + b * v i) = (a : ℂ) • S.mix u + (b : ℂ) • S.mix v := by
  simp only [Ways.mix]
  push_cast
  module

/-- **Products of quantities from products of numbers.** -/
theorem mix_mul (u v : Fin 3 → ℝ) : S.mix u * S.mix v = (dot u v : ℂ) • (1 : W →L[ℂ] W) + Complex.I • S.mix (cross u v) := by
  simp only [Ways.mix, add_mul, mul_add, smul_mul_smul_comm, S.one, S.next0, S.next1, S.next2, S.back0, S.back1, S.back2, dot, cross_0, cross_1, cross_2]
  push_cast
  module

theorem dot_comm (u v : Fin 3 → ℝ) : dot u v = dot v u := by simp only [dot]; ring

theorem cross_anti (u v : Fin 3 → ℝ) : cross u v = fun i => (-1 : ℝ) * cross v u i + 0 * cross v u i := by
  refine three ?_ ?_ ?_ <;> · simp only [cross_0, cross_1, cross_2]; ring

/-- The two orders of a product differ by the cross product. -/
theorem mix_apart (u v : Fin 3 → ℝ) : S.mix u * S.mix v - S.mix v * S.mix u = (2 * Complex.I) • S.mix (cross u v) := by
  rw [mix_mul, mix_mul, dot_comm v u, cross_anti v u, mix_lin]
  push_cast
  module

/-- **The two orders together give a number.** -/
theorem both (u v : Fin 3 → ℝ) : S.mix u * S.mix v + S.mix v * S.mix u = (2 * dot u v : ℂ) • (1 : W →L[ℂ] W) := by
  rw [mix_mul, mix_mul, dot_comm v u, cross_anti v u, mix_lin]
  push_cast
  module

#print axioms cross_0
#print axioms cross_1
#print axioms cross_2
#print axioms three
#print axioms none_left
#print axioms none_any
#print axioms Ways.back0
#print axioms Ways.back1
#print axioms Ways.back2
#print axioms mix_star
#print axioms mix_lin
#print axioms mix_mul
#print axioms dot_comm
#print axioms cross_anti
#print axioms mix_apart
#print axioms both
end Threeways
