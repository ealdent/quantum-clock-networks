import GowdyVolumeNarrowForms
import GowdyVolumePhaseBase

/-! # The common initial energy at fixed preparation scale -/
noncomputable section
namespace ADM.Gowdy.VolumeNarrow
open VolumeRotor
open VolumeTrial (product product_support)
open VolumeGraph (fixed spacing spacing_pos spacing_cover diff square square_inner)
open VolumeMoving (physical physicalT physicalV)
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 300000
set_option maxRecDepth 3400
open VolumePhase (μ)

theorem cost_add (H : ℝ) :
    kineticCost H + VolumeTrial.cost 0 0 = VolumeTrial.cost H 0 := by
  rw [kineticCost,VolumeTrial.cost,VolumeTrial.cost,Real.exp_zero,abs_zero]
  ring

private theorem initial_mean {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {N : ℕ} [NeZero N]
    (A : VolumeGraph.Lattice N E) (x : fixed A) :
    VolumeAccel.mean ((physical A).C 0) x =
      VolumeAccel.mean (physicalT A) x + VolumeAccel.mean (physicalV A) x := by
  rw [VolumeMoving.physical_split,Real.exp_zero,one_pow,one_smul,VolumeAccel.mean_add]

variable (N m : ℕ) [NeZero N] [NeZero m] (hbar : ℝ) {δ η R : ℝ}
local notation "A" => lattice N m δ η hbar
local notation "v" => state N m δ η hbar R

theorem zero_form :
    (⟪v,(physical A).C 0 v⟫_ℂ).re =
      (⟪v,physicalT A v⟫_ℂ).re + (⟪v,physicalV A v⟫_ℂ).re :=
  initial_mean A v

theorem form_upper (hR : 1 ≤ R) (hδ : 0 < δ) (hη : 0 < η) :
    (⟪v,(physical A).C 0 v⟫_ℂ).re ≤ VolumeTrial.cost (R*hbar) 0 * (N:ℝ)^2 := by
  rw [zero_form,← cost_add,add_mul]
  refine add_le_add (kinetic_bound hbar hR hδ hη) ((potential_bound (m:=m) (N:=N) (δ:=δ) (η:=η) hbar hR).trans ?_)
  exact mul_le_mul_of_nonneg_right (div_le_self (VolumeTrial.cost_pos _ _).le
    (one_le_pow₀ hR)) (sq_nonneg _)

theorem upper (hR : 1 ≤ R) (hδ : 0 < δ) (hη : 0 < η) :
    μ (physical A) v N 0 ≤ VolumeTrial.cost (R*hbar) 0 := by
  rw [μ,VolumeProp.self]
  exact (div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos _)))).mpr
    (form_upper N m hbar hR hδ hη)

theorem same_initial :
    μ (VolumeGraph.physical A) v N 0 = μ (physical A) v N 0 := by
  rw [μ,μ,VolumeProp.self,VolumeProp.self,VolumeMoving.physical_zero]

theorem form_bound (b : ℝ) (hR : 1 ≤ R) (hδ : 0 < δ) (hη : 0 < η) :
    (⟪v,(physical A).C b v⟫_ℂ).re ≤ VolumeMoving.cost (R*hbar) b * (N:ℝ)^2 := by
  rw [VolumeMoving.cost,mul_assoc]
  refine (VolumeMoving.physical_compare _ b _).trans ?_
  rw [← VolumeMoving.physical_zero]
  exact mul_le_mul_of_nonneg_left (form_upper N m hbar hR hδ hη) (sq_nonneg _)

#print axioms cost_add
#print axioms zero_form
#print axioms form_upper
#print axioms upper
#print axioms same_initial
#print axioms form_bound
end ADM.Gowdy.VolumeNarrow
