import GowdyVolumeUVAmpSqueezed
import GowdyProductKernel

/-! # Determinant-one labels for the single-mode Hilbert space -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
set_option maxRecDepth 2800

abbrev Labels := {z : ℂ × ℂ // ‖z.1‖^2 - ‖z.2‖^2 = 1}

def ray (z : Labels) : Oscillator := squeezed z.val.1 z.val.2

theorem ray_apply (z : Labels) (j : ℕ) :
    ray z j = z.val.1⁻¹ * (z.val.2 / z.val.1)^j :=
  squeezed_apply z.property _

theorem ray_inner (z w : Labels) :
    ⟪ray z, ray w⟫_ℂ = (conj z.val.1 * w.val.1 - conj z.val.2 * w.val.2)⁻¹ :=
  inner_squeezed z.property w.property

theorem ray_norm (z : Labels) : ‖ray z‖ = 1 := norm_squeezed z.property

theorem ray_continuous : Continuous ray :=
  continuous_squeezed continuous_subtype_val.fst continuous_subtype_val.snd (fun z => z.property)

#print axioms Labels
#print axioms ray
#print axioms ray_apply
#print axioms ray_inner
#print axioms ray_norm
#print axioms ray_continuous

end ADM.Gowdy.VolumeUV
