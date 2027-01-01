import GowdyVolumeGraphBase
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.ZMod.ValMinAbs

/-! # Operators on finite configuration spaces

The pullback of a configuration permutation is unitary. Real
multiplication operators and the imaginary centered differences of
oppositely oriented permutations are self-adjoint.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 2800

abbrev Wave (ι : Type) := EuclideanSpace ℂ ι
abbrev Operator (ι : Type) [Fintype ι] := Wave ι →L[ℂ] Wave ι

variable {ι : Type} [Fintype ι]

def pull (e : Equiv.Perm ι) : Op (Wave ι) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm

theorem pull_apply (e : Equiv.Perm ι) (x : Wave ι) (c : ι) :
    pull e x c = x (e c) := rfl

theorem pull_symm_apply (e : Equiv.Perm ι) (x : Wave ι) (c : ι) :
    (pull e).symm x c = x (e.symm c) := by
  rw [pull,LinearIsometryEquiv.piLpCongrLeft_symm]
  rfl

private def pointwise (a : ι → ℂ) : Wave ι →ₗ[ℂ] Wave ι where
  toFun x := WithLp.toLp 2 fun c => a c * x c
  map_add' x y := by ext c; simp [mul_add]
  map_smul' z x := by ext c; simp [mul_left_comm]

def diagonalMap : (ι → ℂ) →ₐ[ℂ] Operator ι where
  toFun a := (pointwise a).toContinuousLinearMap
  map_zero' := by
    ext x c
    change (0:ℂ) * x c = 0
    exact zero_mul _
  map_one' := by
    ext x c
    change (1:ℂ) * x c = x c
    exact one_mul _
  map_add' a b := by
    ext x c
    exact add_mul (a c) (b c) (x c)
  map_mul' a b := by
    ext x c
    exact mul_assoc (a c) (b c) (x c)
  commutes' z := by
    ext x c
    rfl

theorem diagonalMap_apply (a : ι → ℂ) (x : Wave ι) (c : ι) :
    diagonalMap a x c = a c * x c := rfl

def diagonal (a : ι → ℝ) : Operator ι := diagonalMap fun c => (a c : ℂ)

theorem diagonal_apply (a : ι → ℝ) (x : Wave ι) (c : ι) :
    diagonal a x c = (a c : ℂ) * x c := rfl

theorem diagonal_sa (a : ι → ℝ) : IsSelfAdjoint (diagonal a) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪diagonal a x,y⟫_ℂ = ⟪x,diagonal a y⟫_ℂ
  simp only [PiLp.inner_apply,RCLike.inner_apply,diagonal_apply,map_mul,Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem diagonal_exp (a : ι → ℝ) :
    diagonal (fun c => Real.exp (a c)) = NormedSpace.exp ℂ (diagonal a) := by
  have hc : Continuous (diagonalMap (ι := ι)) :=
    (diagonalMap (ι := ι)).toLinearMap.continuous_of_finiteDimensional
  rw [diagonal,diagonal,← NormedSpace.map_exp ℂ diagonalMap hc]
  congr 1
  funext c
  rw [Pi.coe_exp,Complex.ofReal_exp,Complex.exp_eq_exp_ℂ]

theorem diagonal_neg (a : ι → ℝ) :
    diagonal (fun c => -a c) = -diagonal a := by
  ext x c
  change ((-a c : ℝ) : ℂ) * x c = -((a c : ℂ) * x c)
  rw [Complex.ofReal_neg,neg_mul]

/-- A real coefficient multiplying −i times forward minus backward shift. -/
def center (e : Equiv.Perm ι) (a : ℝ) : Operator ι :=
  (-Complex.I * (a:ℂ)) • ((pull e : Operator ι) - ((pull e).symm : Operator ι))

theorem center_apply (e : Equiv.Perm ι) (a : ℝ) (x : Wave ι) (c : ι) :
    center e a x c = -Complex.I * a * (x (e c) - x (e.symm c)) := by
  change -Complex.I * a * (pull e x c - (pull e).symm x c) = _
  rw [pull_apply,pull_symm_apply]

theorem center_sa (e : Equiv.Perm ι) (a : ℝ) : IsSelfAdjoint (center e a) := by
  rw [IsSelfAdjoint,center,star_smul]
  erw [star_sub (pull e : Operator ι) ((pull e).symm : Operator ι),
    (pull e).star_eq_symm,(pull e).symm.star_eq_symm,LinearIsometryEquiv.symm_symm,
    Complex.star_def,map_mul,Complex.conj_neg_I,Complex.conj_ofReal,
    neg_mul,neg_smul,← smul_neg,neg_sub]

def uniform (ι : Type) : Wave ι := WithLp.toLp 2 fun _ => (1:ℂ)

omit [Fintype ι] in
theorem uniform_apply (c : ι) : uniform ι c = 1 := rfl

omit [Fintype ι] in
theorem uniform_ne_zero [Nonempty ι] : uniform ι ≠ 0 := by
  obtain ⟨c⟩ := ‹Nonempty ι›
  exact fun h => one_ne_zero (α := ℂ) (congrArg (fun x : Wave ι => x c) h)

theorem pull_uniform (e : Equiv.Perm ι) : pull e (uniform ι) = uniform ι := by
  ext c
  rfl

theorem center_uniform (e : Equiv.Perm ι) (a : ℝ) : center e a (uniform ι) = 0 := by
  ext c
  rw [center_apply,uniform_apply,uniform_apply,sub_self,mul_zero]
  rfl

#print axioms Wave
#print axioms Operator
#print axioms pull
#print axioms pull_apply
#print axioms pull_symm_apply
#print axioms diagonalMap
#print axioms diagonalMap_apply
#print axioms diagonal
#print axioms diagonal_apply
#print axioms diagonal_sa
#print axioms diagonal_exp
#print axioms diagonal_neg
#print axioms center
#print axioms center_apply
#print axioms center_sa
#print axioms uniform
#print axioms uniform_apply
#print axioms uniform_ne_zero
#print axioms pull_uniform
#print axioms center_uniform
end ADM.Gowdy.VolumeRotor
