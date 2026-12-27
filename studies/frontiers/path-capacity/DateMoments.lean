import Frontiers.path_capacity.extensions.UniformMotion

/-! Quadratic control of the variation of any Hermitian observable between two nearby states, using second moments rather than an operator norm bound. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead

open scoped RealInnerProductSpace
variable {S : CMat (Fin d)}

theorem young (x y : Amp (Fin d)) (m a : ℝ) :
    2*m*a*⟪x,y⟫ ≤ m^2*‖x‖^2 + a^2*‖y‖^2 := by
  have w := sq_nonneg ‖m • x - a • y‖
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs] at w
  linarith only [w]

theorem moment (s : S.IsHermitian) (X : CMat (Fin d)) :
    ‖ket (S*X)‖^2 = value (S*S) (X*Xᴴ) := by
  rw [← real_inner_self_eq_norm_sq,← inner_value,lift_trace,lift_trace,
    conjTranspose_mul,s.eq,Matrix.mul_assoc,Matrix.mul_assoc S]

theorem moment_change (s : S.IsHermitian) (X Y : CMat (Fin d)) (m a : ℝ) :
    m*a*(value S (X*Xᴴ) - value S (Y*Yᴴ)) ≤ m^2 * ‖ket X-ket Y‖^2 +
      a^2/2 * (value (S*S) (X*Xᴴ) + value (S*S) (Y*Yᴴ)) := by
  have b := add_le_add (young (ket X-ket Y) (ket (S*X)) m a)
    (young (ket X-ket Y) (ket (S*Y)) m a)
  rw [moment s,moment s,← mul_add,← inner_add_right,
    show ket (S*X) + ket (S*Y) = ket (S*(X+Y)) by rw [Matrix.mul_add];rfl,
    difference s] at b
  linarith only [b]

theorem chord (x y : Amp (Fin d)) (hx : ‖x‖=1) (hy : ‖y‖=1) {z : ℝ}
    (e : ⟪x,y⟫ = cos z) : ‖x-y‖^2 ≤ z^2 := by
  rw [norm_sub_sq_real,hx,hy,e]
  have a : |sin (z/2)| ≤ |z/2| := abs_sin_le_abs
  have h := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs,sq_abs] at h
  rw [show cos z = 1-2*(sin (z/2))^2 by
    have r := cos_two_mul (z/2)
    rw [show 2*(z/2)=z by ring] at r
    linarith [sin_sq_add_cos_sq (z/2)]]
  linarith

end
end DateBit
