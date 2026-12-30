import ModularTime.RayMetric

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise

variable {a b c u v t : ℝ}

theorem triangle_scalar (p : 0 ≤ u) (q : 0 ≤ v)
    (f : a^2+u^2 = 1) (g : b^2+v^2 = 1) (h : c^2+t^2 = 1)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (r : a*b-c ≤ u*v) : t ≤ u+v := by
  have x : a*b ≤ 1 := by nlinarith [sq_nonneg (a-b)]
  have j : 1-a^2*b^2 ≤ u^2+v^2 := by
    rw [show a^2 = 1-u^2 by linarith,show b^2 = 1-v^2 by linarith]
    nlinarith [sq_nonneg (u*v)]
  have l : a^2*b^2-c^2 ≤ 2*(u*v) := by
    linarith [sq_nonneg (a*b-c),mul_le_mul_of_nonneg_left r (mul_nonneg a0 b0),
      mul_le_mul_of_nonneg_right x (mul_nonneg p q)]
  nlinarith

theorem probability_scalar (p : 0 ≤ u) (q : 0 ≤ v)
    (f : a^2+u^2 = 1) (g : b^2+v^2 = 1) (h : c^2+t^2 = 1)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (r : c-a*b ≤ u*v) :
    (a^2-b^2)^2 ≤ t^2 ∧ (a^2-b^2)^2 ≤ 2*t^2*(a^2+b^2-2*a^2*b^2) := by
  have l : (a*v-b*u)^2 ≤ t^2 := by
    have F := congrArg (fun x : ℝ => x*(b^2+v^2)) f
    dsimp at F
    have i : c^2 ≤ (a*b+u*v)^2 := pow_le_pow_left₀ c0 (by linarith) _
    linarith
  have k : a^2-b^2 = (a*v-b*u)*(a*v+b*u) := by
    linear_combination b^2*f - a^2*g
  have j : (a*v+b*u)^2 ≤ 1 := by
    have y : a*v+b*u ≤ 1 := by linarith [sq_nonneg (a-v),sq_nonneg (b-u)]
    nlinarith [mul_nonneg a0 q,mul_nonneg b0 p]
  have s : (a*v+b*u)^2 ≤ 2*(a^2+b^2-2*a^2*b^2) := by
    have F := congrArg (fun x : ℝ => x*b^2) f
    have G := congrArg (fun x : ℝ => x*a^2) g
    dsimp at F G
    linarith [sq_nonneg (a*v-b*u)]
  rw [k,mul_pow]
  constructor
  · exact (mul_le_of_le_one_right (sq_nonneg _) j).trans l
  linarith [mul_le_mul l s (sq_nonneg _) (sq_nonneg _)]

end ModularTime.Comparison.Noise
end
