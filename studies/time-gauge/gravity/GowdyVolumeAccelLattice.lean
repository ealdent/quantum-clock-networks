import GowdyVolumeAccelExpansion
import GowdyVolumeGraph

/-! # Velocity and acceleration on the cyclic fixed space -/
noncomputable section
namespace ADM.Gowdy.VolumeAccel
open History VolumeProp VolumeGraph Filter Real
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
set_option maxRecDepth 2900

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {N : ℕ} [NeZero N] (A : Lattice N E)

def permanent := (2*π*spacing N) • ∑ i, staticPart A i
def growing := (2*π*spacing N) • ∑ i, movingPart A i

theorem compress_affine (T S : E →L[ℂ] E) (c : ℝ) :
    compress A (T + c • S) = compress A T + c • compress A S := by
  ext1 x
  simp only [compress,ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,map_add]
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul]

def physicalExpansion : Expansion (physical A) where
  drift := compress A (P A)
  base := compress A (permanent A)
  weight := compress A (growing A)
  drift_eq _ := rfl
  split b := by
    change compress A (C A b) = _
    rw [C_split,compress_affine]
    rfl

def modelExpansion : Expansion (model A) where
  drift := P A
  base := permanent A
  weight := growing A
  drift_eq _ := rfl
  split := C_split A

theorem growing_fixed (x : fixed A) :
    ((physicalExpansion A).weight x : E) = growing A x := by
  have he (b : ℝ) : (((physical A).C b x : fixed A) : E) = C A b x := physical_C A b x
  have h (b : ℝ) :
      (((physicalExpansion A).base x : fixed A) : E) +
        Real.exp b ^ 2 • (((physicalExpansion A).weight x : fixed A) : E) =
      permanent A x + Real.exp b ^ 2 • growing A x := by
    have hb := he b
    rw [(physicalExpansion A).split,C_split,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,Submodule.coe_add,Submodule.coe_smul_of_tower,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply] at hb
    exact hb
  have h₀ := h 0
  rw [Real.exp_zero,one_pow,one_smul,one_smul] at h₀
  have ht := congrArg₂ (· - ·) (h 1) h₀
  dsimp only at ht
  rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub] at ht
  have hn : Real.exp 1 ^ 2 - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ (Real.one_lt_exp_iff.mpr one_pos) (by decide : 2 ≠ 0)).ne'
  apply smul_right_injective E hn
  dsimp only
  rw [sub_smul,sub_smul,one_smul,one_smul]
  exact ht

theorem physical_acceleration (b : ℝ) (x : fixed A) :
    (numerator (physical A) b x : E) =
      (2*Real.exp b^2) • growing A x + Complex.I •
        (P A (C A b x) - C A b (P A x)) := by
  rw [numerator,((physicalExpansion A).derivative b).deriv,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,bracket_apply,Submodule.coe_add,Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower,Submodule.coe_sub,growing_fixed,physical_P,physical_C,
    physical_C,physical_P]

theorem physical_derivative (k a b : ℝ) (x : fixed A) :
    HasDerivAt (velocity (physical A) k a x)
      (mean (numerator (physical A) b) (U (physical A) k a b x) / k^2) b :=
  velocity_derivative _ _ _ _ _ ((physicalExpansion A).derivative b).differentiableAt


#print axioms permanent
#print axioms growing
#print axioms compress_affine
#print axioms physicalExpansion
#print axioms modelExpansion
#print axioms growing_fixed
#print axioms physical_acceleration
#print axioms physical_derivative
end ADM.Gowdy.VolumeAccel
