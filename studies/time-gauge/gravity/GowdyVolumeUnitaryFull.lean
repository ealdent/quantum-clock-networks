import GowdyVolumeUnitaryOnto

/-! # For the square root the only obstruction is a zero mode on a set of positive measure -/
noncomputable section
namespace ADM.Gowdy.VolumeUnitary
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open VolumeChart VolumeCurrent
open scoped InnerProductSpace ENNReal
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F) {x z : Kin E} {R : ℝ}

variable (A)

theorem factor_zero_iff (b : ℝ) (v : E) : G.B b v = 0 ↔ A.C b v = 0 := by
  rw [← G.square_apply]
  refine ⟨fun h => by rw [h,map_zero],fun h => ?_⟩
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [← ContinuousLinearMap.adjoint_inner_left,h,inner_zero_left]

theorem root_dense_iff (b : ℝ) :
    DenseRange ((canonical A).B b) ↔ ∀ v, A.C b v = 0 → v = 0 := by
  rw [dense_iff]
  have he : ContinuousLinearMap.adjoint ((canonical A).B b) = (canonical A).B b :=
    (root_self A b).star_eq
  simp only [he,factor_zero_iff]

theorem full_iff [TopologicalSpace.SeparableSpace E] (c : ℝ) :
    Function.Surjective (chart (canonical A) c) ↔
      ∀ᵐ b : ℝ, ∀ v, A.C b v = 0 → v = 0 := by
  simp only [onto_iff,root_dense_iff]

def full (h : ∀ᵐ b : ℝ, ∀ v, A.C b v = 0 → v = 0) (c : ℝ) :
    Kin E ≃ₗᵢ[ℂ] Kin (Fibre E E) :=
  LinearIsometryEquiv.ofSurjective (chart (canonical A) c) (onto (canonical A) c (by
    filter_upwards [h] with b hb
    exact (root_dense_iff A b).mpr hb))

theorem full_apply (h : ∀ᵐ b : ℝ, ∀ v, A.C b v = 0 → v = 0) (c : ℝ) (x : Kin E) :
    full A h c x = chart (canonical A) c x := rfl

#print axioms factor_zero_iff
#print axioms root_dense_iff
#print axioms full_iff
#print axioms full
#print axioms full_apply

end ADM.Gowdy.VolumeUnitary
