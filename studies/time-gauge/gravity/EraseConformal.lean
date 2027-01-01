import EraseMotion

/-! # Three conformal directions selected by integrated volume powers -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 2048

namespace Erase

theorem three_halves_mom (z : Q) :
    region.mom z (metric.v * halfDensity) =
      pack (volumeCovector z ((3/2:ℝ) • region.read z halfDensity)) := by
  apply mom_of_symmetric _ _ _ (volume_symmetric _ _)
  intro u hu
  rw [Region.velocity_mul,velocity_halfDensity,velocity_v,read_v,project_pack _ hu,
    unpack_pack,Symbol.test,volume_contract]
  change avg _ = avg _
  apply congrArg avg
  rw [halfWeight,halfDensity,map_mul (region.read z),read_v]
  apply eval_ext
  intro x
  simp only [map_mul,map_add,map_smul,smul_eq_mul]
  rw [show eval x (half R) = 1/2 from rfl]
  ring

theorem gamma_conformal (z : Q) (a f b : L) (r : ℝ)
    (h : region.mom z a = pack (volumeCovector z (r • region.read z f))) :
    region.calculus.value z (Γ a b) =
      (-r/8) * region.calculus.value z (Conformal.Z f b) := by
  have e : step a z = (-r/8) • region.atPoint z (Conformal.field f) := by
    rw [stepVolume h,Conformal.read_field]
    funext j
    rcases j with _ | ⟨i,k⟩
    · change (0:R) = (-r/8) • (0:R)
      rw [smul_zero]
    · change ((-1/4:ℝ) • (r • region.read z f)) * (g z).q i k =
        (-r/8) • (2 * region.read z f * (g z).q i k)
      apply eval_ext
      intro x
      simp only [map_smul,map_mul,map_ofNat,smul_eq_mul]
      ring
  rw [gamma_step,e,map_smul,map_smul,smul_eq_mul,Region.euler,Z_value]

end Erase

theorem gamma_conformal_one (z : Q) (b : L) :
    region.calculus.value z (Γ metric.v b) =
      (-1/8:ℝ) * region.calculus.value z (Conformal.Z 1 b) := by
  apply Erase.gamma_conformal z _ _ _ 1
  rw [one_smul,map_one,metric_volume_mom]

theorem gamma_conformal_v (z : Q) (b : L) :
    region.calculus.value z (Γ squareDensity b) =
      (-1/4:ℝ) * region.calculus.value z (Conformal.Z metric.v b) := by
  rw [gamma_step,Erase.velocity_square,map_smul,smul_eq_mul]
  rfl

theorem gamma_conformal_half (z : Q) (b : L) :
    region.calculus.value z (Γ (metric.v * halfDensity) b) =
      (-3/16:ℝ) * region.calculus.value z (Conformal.Z halfDensity b) := by
  rw [Erase.gamma_conformal _ _ _ _ _ (Erase.three_halves_mom z)]
  ring

#print axioms Erase.three_halves_mom
#print axioms Erase.gamma_conformal
#print axioms gamma_conformal_one
#print axioms gamma_conformal_v
#print axioms gamma_conformal_half
end ADM.Quantum.NormalField
