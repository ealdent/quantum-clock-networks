import GowdyVolumeMovingMesh
import GowdyVolumeTrial

/-! # A single cyclic trial state for the two regulators

The physical interaction at zero log area agrees as an operator.
An upper envelope at every log area follows from positivity of both
terms in the moving-coordinate interaction.
-/
noncomputable section
namespace ADM.Gowdy.VolumeMoving
open VolumeGraph (fixed spacing spacing_pos square square_sa square_inner square_smul diff)
open VolumeProp
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200

open VolumeTrial (state state_norm)
open VolumeRotor (lattice)
section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {N : ℕ} [NeZero N] (A : VolumeGraph.Lattice N E)

theorem physical_compare (b : ℝ) (x : fixed A) :
    (⟪x,(physical A).C b x⟫_ℂ).re ≤
      Real.exp (max b 0)^2 * (⟪x,(VolumeGraph.physical A).C 0 x⟫_ℂ).re := by
  have h₁ : 1 ≤ Real.exp (max b 0)^2 :=
    one_le_pow₀ (Real.one_le_exp_iff.mpr (le_max_right _ _))
  have h₂ : Real.exp b^2 ≤ Real.exp (max b 0)^2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (le_max_left _ _)) _
  rw [← physical_zero,physical_split,physical_split,Real.exp_zero,one_pow,one_smul,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    inner_add_right,inner_add_right,Complex.add_re,Complex.add_re,← Complex.coe_smul,
    inner_smul_right,Complex.re_ofReal_mul,mul_add]
  exact add_le_add (le_mul_of_one_le_left (physicalT_pos A x) h₁)
    (mul_le_mul_of_nonneg_right h₂ (physicalV_pos A x))
end

def cost (hbar b : ℝ) := Real.exp (max b 0)^2 * VolumeTrial.cost hbar 0

theorem cost_pos (hbar b : ℝ) : 0 < cost hbar b :=
  mul_pos (by positivity) (VolumeTrial.cost_pos _ _)

theorem cost_zero (hbar : ℝ) : cost hbar 0 = VolumeTrial.cost hbar 0 := by
  rw [cost,max_self,Real.exp_zero,one_pow,one_mul]

theorem cost_mono (hbar : ℝ) : Monotone (cost hbar) := by
  intro a b hab
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (max_le_max hab le_rfl)) 2)
    (VolumeTrial.cost_pos _ _).le

variable {δ η : ℝ}

theorem state_bound (N m : ℕ) [NeZero N] [NeZero m] (hbar b : ℝ)
    (hδ : 0 < δ) (hη : 0 < η) :
    (⟪state N m δ η hbar,(physical (lattice N m δ η hbar)).C b
      (state N m δ η hbar)⟫_ℂ).re ≤ cost hbar b * (N:ℝ)^2 := by
  rw [cost,mul_assoc]
  refine (physical_compare _ b _).trans ?_
  exact mul_le_mul_of_nonneg_left (VolumeTrial.state_bound N m hbar 0 hδ hη) (sq_nonneg _)

theorem witness (N m : ℕ) [NeZero N] [NeZero m] (hbar : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ y : fixed (lattice N m δ η hbar), ‖y‖ = 1 ∧ ∀ b : ℝ,
      (⟪y,(physical (lattice N m δ η hbar)).C b y⟫_ℂ).re ≤ cost hbar b * (N:ℝ)^2 ∧
      (⟪y,(VolumeGraph.physical (lattice N m δ η hbar)).C b y⟫_ℂ).re ≤
        VolumeTrial.cost hbar b * (N:ℝ)^2 :=
  ⟨state N m δ η hbar,state_norm N m δ η hbar,fun b =>
    ⟨state_bound N m hbar b hδ hη,VolumeTrial.state_bound N m hbar b hδ hη⟩⟩


#print axioms physical_compare
#print axioms cost
#print axioms cost_pos
#print axioms cost_zero
#print axioms cost_mono
#print axioms state_bound
#print axioms witness
end ADM.Gowdy.VolumeMoving
