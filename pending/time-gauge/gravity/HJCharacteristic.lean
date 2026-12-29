import HJHomogeneous

/-!
# The characteristic shift in the classical ADM Hamiltonian

Both terms in the Hamiltonian are the actual ADM data at unit lapse,
with zero scalar self-interaction and unrestricted scalar field. The
volume shift is applied at each configuration before linearization.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

def classicalADM (Λ : ℝ) (z : Q) (p : Fields J) : ℝ :=
  pairing p ((kernel 1).A z p) +
    region.calculus.value z (normal (Interaction.const 0) Λ 1).U

def movedMomentum (c : ℝ) (z : Q) (p : Fields J) : Fields J :=
  c • momentumAt z volume + p

theorem volume_push (z : Q) :
    (kernel 1).A z (momentumAt z volume) = (-1/4 : ℝ) • metricDilation.X z := by
  rw [volume, momentumAt_label]
  exact volume_dilation z

theorem volume_energy (z : Q) :
    pairing (momentumAt z volume) ((kernel 1).A z (momentumAt z volume)) =
      -3/8 * volume.val z := by
  change (pairAt 1 volume volume).val z = _
  rw [volume_pair, localVolume, smeared_one, Submodule.coe_smul_of_tower, Pi.smul_apply]
  rfl

theorem classicalADM_split (Λ : ℝ) (z : Q) (p : Fields J) :
    classicalADM Λ z p = pairing p ((kernel 1).A z p) +
      2 * Λ * volume.val z + (curvature 1).val z := by
  rw [classicalADM, potential_split, value_add, value_smul, smeared_one]
  change _ + ((curvature 1).val z + 2 * Λ * volume.val z) = _
  ring

theorem characteristic_shift {Λ c : ℝ} (hc : c^2 = 16*Λ/3) (z : Q) (p : Fields J) :
    classicalADM Λ z (movedMomentum c z p) =
      pairing p ((kernel 1).A z p) + (curvature 1).val z -
        c/2 * pairing p (metricDilation.X z) := by
  rw [classicalADM_split, movedMomentum, map_add, map_smul, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, map_add, map_add, map_smul,
    map_smul, (kernel 1).sym z (momentumAt z volume) p, volume_energy, volume_push,
    map_smul]
  simp only [smul_eq_mul]
  linear_combination (-3/8 * volume.val z) * hc

/-- Cancel the characteristic drift by adding its opposite, keeping
the exact nonlinear potential and kinetic metric. -/
def movingADM (Λ c : ℝ) (z : Q) (p : Fields J) : ℝ :=
  classicalADM Λ z (movedMomentum c z p) + c/2 * pairing p (metricDilation.X z)

theorem movingADM_eq {Λ c : ℝ} (hc : c^2 = 16*Λ/3) (z : Q) (p : Fields J) :
    movingADM Λ c z p = pairing p ((kernel 1).A z p) + (curvature 1).val z := by
  rw [movingADM, characteristic_shift hc, sub_add_cancel]

#print axioms volume_push
#print axioms volume_energy
#print axioms classicalADM_split
#print axioms characteristic_shift
#print axioms movingADM_eq
end ADM.Quantum.HJ
