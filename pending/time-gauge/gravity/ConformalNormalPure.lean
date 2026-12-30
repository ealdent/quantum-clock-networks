import ConformalNormalMatter
import HalfLapseWeight

/-! # Removing only the scalar spatial energy

On the same polynomial wave space the ordinary kinetic term is
retained, including the scalar momentum. Removing the spatial
gradient potential gives a strictly ultralocal remainder.
-/
noncomputable section
namespace ADM.Quantum.Conformal
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000
open HJ NormalField


def withoutGradient (u : Interaction) (Λ : ℝ) : Op Wave :=
  gravK 1 + mult (localPart u Λ - curvature)

theorem withoutGradient_eq (u : Interaction) (Λ : ℝ) :
    withoutGradient u Λ = H u Λ 1 - mult matterGradient := by
  rw [withoutGradient,unit_H,energy_parts,show localPart u Λ + matterGradient - curvature =
    (localPart u Λ - curvature) + matterGradient by ring,mult_add]
  abel

theorem scalar_ultralocal : Ultralocal scalar := by
  intro z r h
  rw [velocity_scalar,velocity_scalar]
  change (2:ℝ)⁻¹ • (r * h none + r * h none) = r * ((2:ℝ)⁻¹ • (h none + h none))
  rw [← mul_add,mul_smul_comm]

theorem localPart_ultralocal (u : Interaction) (Λ : ℝ) : Ultralocal (localPart u Λ) := by
  intro z r h
  simp only [localPart,Region.velocity_mul,Region.velocity_add,Region.velocity_real,
    Half.volume_density.ultra z r h,u.field,scalar_ultralocal z r h]
  ring

theorem ultra_add {a b : L} (ha : Ultralocal a) (hb : Ultralocal b) : Ultralocal (a+b) := by
  intro z r h
  rw [Region.velocity_add,Region.velocity_add,ha,hb,mul_add]

theorem ultra_three {a : L} (ha : Ultralocal a) : Ultralocal (3*a) := by
  rw [show 3*a = a+a+a by ring]
  exact ultra_add (ultra_add ha ha) ha

theorem withoutGradient_force (u : Interaction) (Λ : ℝ) :
    force (withoutGradient u Λ) = mult (3 * localPart u Λ - 2*curvature) := by
  have e := traced_parts u Λ 0 (map_zero (Z 1))
  rw [add_zero,mul_zero,add_zero] at e
  rw [withoutGradient,force_potential,e]

theorem withoutGradient_ultralocal (u : Interaction) (Λ : ℝ) :
    Ultralocal (3 * localPart u Λ) := ultra_three (localPart_ultralocal u Λ)

#print axioms withoutGradient_eq
#print axioms scalar_ultralocal
#print axioms localPart_ultralocal
#print axioms withoutGradient_force
#print axioms withoutGradient_ultralocal
end ADM.Quantum.Conformal
