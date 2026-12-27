import Frontiers.path_capacity.extensions.QubitFidelity
import Frontiers.path_capacity.extensions.SphereTriangle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The qubit hemisphere: doubling Bures angles gives ordinary spherical
angles on the unit 3-sphere. This avoids differentiability, an invertibility
assumption and any hypothesis on common purifications. -/
namespace PathQubit
open Real Matrix SignalInfo SignalRead
open scoped MatrixOrder ComplexOrder RealInnerProductSpace
noncomputable section
variable {A B : Q}

abbrev Space := EuclideanSpace ℝ (Fin 4)
def lift (A : Q) : Space :=
  WithLp.toLp 2 ![(A 0 0).re - (A 1 1).re,2*(A 0 1).re,2*(A 0 1).im,height A]

theorem im_diag (h : A.PosSemidef) (i : Fin 2) : (A i i).im = 0 := by
  have u := congrArg Complex.im (h.isHermitian.apply i i)
  rw [Complex.star_def,Complex.conj_im] at u
  linarith

theorem lift_inner (h : A.PosSemidef) (k : B.PosSemidef) (t : A.trace = 1) (v : B.trace = 1) :
    ⟪lift A,lift B⟫ = 2 * (A*B).trace.re - 1 + height A * height B := by
  have diag (C : Q) (r : C.trace = 1) : (C 1 1).re = 1 - (C 0 0).re := by
    have d := congrArg Complex.re r
    simp only [trace,diag_apply,Fin.sum_univ_two,Complex.add_re,Complex.one_re] at d
    linarith
  simp [PiLp.inner_apply,RCLike.inner_apply,lift,Fin.sum_univ_four,trace,Matrix.mul_apply,
    Fin.sum_univ_two,← h.isHermitian.apply 1 0,← k.isHermitian.apply 1 0,im_diag h,im_diag k,
    diag A t,diag B v]
  ring

theorem unit_lift (h : A.PosSemidef) (t : A.trace = 1) : ‖lift A‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,lift_inner h h t t,purity h t]
  ring

variable {n : ℕ} (R : Ensemble n (Fin 2))

theorem doubled (i j : Fin n) :
    cos (2 * PathCode.angle R i j) = ⟪lift (R.state i),lift (R.state j)⟫ := by
  rw [lift_inner (R.ps i) (R.ps j) (R.tr i) (R.tr j),Real.cos_two_mul,
    PathCode.cosine_angle,square_fidelity (R.ps i) (R.ps j)]

theorem arc (i j : Fin n) :
    InnerProductGeometry.angle (lift (R.state i)) (lift (R.state j)) =
      2 * PathCode.angle R i j := by
  have v := arccos_le_pi_div_two.mpr (root_ge (R.state i) (R.state j))
  rw [InnerProductGeometry.angle,unit_lift (R.ps i) (R.tr i),unit_lift (R.ps j) (R.tr j),
    mul_one,div_one,← doubled,PathCode.angle]
  exact arccos_cos (by have := arccos_nonneg (root (R.state i) (R.state j)); linarith)
    (by linarith)

theorem triangle (i j k : Fin n) :
    PathCode.angle R i k ≤ PathCode.angle R i j + PathCode.angle R j k := by
  have u := PathSphere.angle_triangle (lift (R.state i)) (lift (R.state j)) (lift (R.state k))
  rw [arc,arc,arc] at u
  linarith

end
end PathQubit
