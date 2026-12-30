import ModularTime.KnownScale

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Frame
variable (C : Frame H) {a b : ℝ}

theorem separation_formula (p : 0 < a) (q : a < 1) (m : 0 < b) (n : b < 1) (t : ℝ) :
    separate (C.dated a t) (C.dated b t)^2 =
      (a-b)^2 * (1-a*b) / (a+b-2*a*b)^2 := by
  have y : 0 < a+b-2*a*b := by
    linarith [mul_pos p (sub_pos.mpr n),mul_pos m (sub_pos.mpr q)]
  have h : 0 < (2-a-b)/(a+b-2*a*b) := div_pos (by linarith) y
  rw [symmetric,show C.dated a t = unitRay (C.raw a t) from rfl,unit_misses (C.unit_dated b t) (C.raw_nonzero _ _),missed,dated,
    unitRay,inner_smul_right,C.raw_cross p q m n,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),Complex.norm_real,Real.norm_of_nonneg h.le,
    mul_pow,inv_pow,C.raw_sq m n,C.raw_sq p q]
  have form (r : ℝ) (v : 0 < r) :
      1 - (1/b)⁻¹*((2-a-b)/r)^2/(1/a) = (r^2-a*b*(2-a-b)^2)/r^2 := by
    field_simp
  rw [form _ y]
  ring

theorem ground_unit : ‖C.g‖ = 1 := by nlinarith [C.norm_ground,norm_nonneg C.g]

theorem to_scale {x : H} (e : ‖x‖ = 1) (r : prob C.g x = a)
    (p : 0 < a) (q : a < 1) (m : 0 < b) (n : b < 1) (t : ℝ) :
    a*separate (C.dated a t) (C.dated b t)^2 ≤ 2*separate x (C.dated b t)^2 := by
  have w := (measured C.ground_unit e (C.unit_dated b t)).2
  rw [C.dated_prob m n,r] at w
  have y : 0 < a+b-2*a*b := by
    linarith [mul_pos p (sub_pos.mpr n),mul_pos m (sub_pos.mpr q)]
  have l : a*(1-a*b) ≤ a+b-2*a*b := by linarith [mul_nonneg m.le (sq_nonneg (1-a))]
  rw [C.separation_formula p q m n,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left l (sq_nonneg (a-b)),mul_le_mul_of_nonneg_right w y.le]

end Frame

end ModularTime.Comparison.Noise
end
