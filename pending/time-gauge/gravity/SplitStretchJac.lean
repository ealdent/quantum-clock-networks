import SplitStretchPull
import Mathlib.LinearAlgebra.Determinant

/-! # The torus Jacobian and the determinant of the full derivative -/

noncomputable section
namespace ADM.Split.Finite.GNS.Stretch
open Real TorusSpace
open scoped ContDiff
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3600
set_option maxRecDepth 3000

variable {a : ℝ}

def J (a : ℝ) : R := 1 + a • cs 0

theorem J_eval (a : ℝ) (x : Point) : eval x (J a) = 1 + a * cos (x 0) := by
  rw [J,map_add,map_smul,map_one,smul_eq_mul,cs_eval]

theorem J_pos (ha : |a| < 1) (x : Point) : 0 < eval x (J a) := by
  rw [J_eval]
  exact VolumeLaw.lower_pos ha _

def b (ha : |a| < 1) : R := reciprocal (J a) fun x => (J_pos ha x).ne'

theorem J_mul_b (ha : |a| < 1) : J a * b ha = 1 := mul_reciprocal _ _

theorem b_pos (ha : |a| < 1) (x : Point) : 0 < eval x (b ha) :=
  inv_pos.mpr (J_pos ha x)

theorem J_ne (hne : a ≠ 0) : J a ≠ 1 := by
  intro h
  have e := congrArg (eval 0) h
  rw [J_eval,map_one,Pi.zero_apply,cos_zero,mul_one] at e
  exact hne (add_eq_left.mp e)

theorem dφ (a : ℝ) (x h : Point) (i : Fin 3) :
    fderiv ℝ (φ a) x h i = (if i = 0 then eval x (J a) else 1) * h i := by
  have d := ((φ_smooth a).differentiable (by simp) x).hasFDerivAt
  have e := (hasFDerivAt_apply (𝕜:=ℝ) i (φ a x)).comp x d
  have q : fderiv ℝ (fun y => φ a y i) x h = fderiv ℝ (φ a) x h i :=
    congrArg (fun L : Point →L[ℝ] ℝ => L h) e.fderiv
  rw [←q]
  by_cases hi : i = 0
  · subst i
    have z := (θ_deriv a (x 0)).hasFDerivAt.comp x (hasFDerivAt_apply (𝕜:=ℝ) 0 x)
    rw [if_pos rfl,J_eval,mul_comm]
    exact congrArg (fun L : Point →L[ℝ] ℝ => L h) z.fderiv
  have eq : (fun y => φ a y i) = (fun y : Point => y i) := by
    funext y
    rw [φ_apply]
    fin_cases i <;> first | rfl | contradiction
  rw [eq,(hasFDerivAt_apply (𝕜:=ℝ) i x).fderiv,if_neg hi,one_mul]
  rfl

theorem J_det (a : ℝ) (x : Point) :
    LinearMap.det (fderiv ℝ (φ a) x).toLinearMap = eval x (J a) := by
  let d : Fin 3 → ℝ := fun i => if i = 0 then eval x (J a) else 1
  have e : LinearMap.toMatrix' (fderiv ℝ (φ a) x).toLinearMap = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change fderiv ℝ (φ a) x _ i = _
    rw [dφ,Matrix.diagonal_apply]
    by_cases h : i = j <;> simp [d,h]
  rw [←LinearMap.det_toMatrix',e,Matrix.det_diagonal]
  simp [d]

theorem b_det (ha : |a| < 1) (x : Point) :
    LinearMap.det (fderiv ℝ (ψ ha) (φ a x)).toLinearMap = eval x (b ha) := by
  have h := fderiv_comp x ((ψ_smooth ha).differentiable (by simp) (φ a x))
    ((φ_smooth a).differentiable (by simp) x)
  rw [show ψ ha ∘ φ a = id from funext (ψ_φ ha),fderiv_id] at h
  apply mul_right_cancel₀ (J_pos ha x).ne'
  rw [←map_mul,mul_comm (b ha),J_mul_b,map_one,←J_det,←LinearMap.det_comp]
  change LinearMap.det ((fderiv ℝ (ψ ha) (φ a x)).comp (fderiv ℝ (φ a) x)).toLinearMap = 1
  rw [←h]
  exact LinearMap.det_id

#print axioms J
#print axioms J_eval
#print axioms J_pos
#print axioms b
#print axioms J_mul_b
#print axioms b_pos
#print axioms J_ne
#print axioms dφ
#print axioms J_det
#print axioms b_det

end ADM.Split.Finite.GNS.Stretch
