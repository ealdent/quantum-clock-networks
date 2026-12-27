import Frontiers.path_capacity.extensions.TestContraction

/-! The difference between two Born probabilities is controlled by the sum and difference of any chosen unit purifications. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open scoped RealInnerProductSpace
variable {A F G X Y : CMat (Fin d)}

theorem swap (h : A.IsHermitian) (U V : CMat (Fin d)) :
    ⟪ket U, ket (A*V)⟫ = ⟪ket V, ket (A*U)⟫ := by
  rw [real_inner_comm (ket (A*U)),lift_trace,lift_trace,conjTranspose_mul,h.eq,Matrix.mul_assoc]

theorem difference (h : A.IsHermitian) (X Y : CMat (Fin d)) :
    ⟪ket X-ket Y,ket (A*(X+Y))⟫ = value A (X*Xᴴ)-value A (Y*Yᴴ) := by
  have u : ket (A*(X+Y)) = ket (A*X) + ket (A*Y) := by rw [Matrix.mul_add];rfl
  rw [u,inner_sub_left,inner_add_right,inner_add_right,inner_value,inner_value,
    swap h X Y]
  ring

theorem binary (f : F.PosSemidef) (g : G.PosSemidef) (e : F+G=1)
    (x : (X*Xᴴ).trace = 1) (y : (Y*Yᴴ).trace = 1) :
    2*|value F (X*Xᴴ)-value F (Y*Yᴴ)| ≤ ‖ket X - ket Y‖*‖ket X + ket Y‖ := by
  have h := (abs_real_inner_le_norm (ket X-ket Y) (ket ((F-G)*(X+Y)))).trans
    (mul_le_mul_of_nonneg_left (shorten f g e (X+Y)) (norm_nonneg _))
  rw [difference (f.1.sub g.1)] at h
  have m (Z : CMat (Fin d)) (t : Z.trace = 1) : value (F-G) Z = 2*value F Z - 1 := by
    have k := congrArg (fun A => value A Z) e
    simp only [value,sub_mul,add_mul,one_mul,trace_sub,trace_add,t,
      Complex.sub_re,Complex.add_re,Complex.one_re] at k ⊢
    linarith only [k]
  rw [m _ x,m _ y,show 2*value F (X*Xᴴ) - 1 - (2*value F (Y*Yᴴ) - 1) =
    2*(value F (X*Xᴴ)-value F (Y*Yᴴ)) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  exact h

end
end DateBit
