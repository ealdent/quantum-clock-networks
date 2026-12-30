import ModularTime.AtomPhase

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace Frame
variable (C : Frame H) {z w : ℂ}

def expRay (z : ℂ) := C.g + coeff z • C.k z
def passed := insert C.g (C.expRay '' {z | ‖z‖ < 1})

theorem inside (a : ‖w‖ < 1) (b : ‖z‖ < 1) :
    ⟪C.k z,C.expRay w⟫_ℂ = coeff w*(1/(1-conj z*w)) := by
  rw [expRay,inner_add_right,C.normal',zero_add,inner_smul_right,C.gram _ _ b a]

theorem active (w : ℂ) : ⟪C.g,C.expRay w⟫_ℂ = 1 := by
  rw [expRay,inner_add_right,C.ground,inner_smul_right,C.normal,mul_zero,add_zero]

def mismatch (z : ℂ) (x : H) :=
  ⟪C.g,x⟫_ℂ - ((gap z:ℂ)/coeff z)*⟪C.k z,x⟫_ℂ

variable [CompleteSpace H]

def augmented (z : ℂ) : H →L[ℂ] H :=
  C.leg z + ((phase z) • (innerSL ℂ C.g -
    ((gap z:ℂ)/coeff z) • innerSL ℂ (C.k z))).smulRight C.g

theorem formula (z : ℂ) (x : H) :
    C.augmented z x = C.leg z x+(phase z*C.mismatch z x) • C.g := rfl

theorem common (b : ‖z‖ < 1) : coeval C.passed (C.augmented z) := by
  have t := member.mpr b.le
  rintro _ (rfl|⟨w,a,rfl⟩)
  · refine ⟨phase z,?_⟩
    rw [formula,C.kills t,mismatch,C.ground,C.normal',mul_zero,sub_zero,mul_one,zero_add]
  refine ⟨pivot z w,?_⟩
  rw [formula,mismatch,active,inside _ a b,transform b a,expRay,map_add,map_smul,
    C.kills t,C.diagonal t a,zero_add,smul_add,smul_comm (coeff w),add_comm]

end Frame

end ModularTime.Comparison.Noise
end
