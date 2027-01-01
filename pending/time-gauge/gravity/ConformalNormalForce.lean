import ConformalNormalKinetic

/-! # The only surviving force is a local multiplier

The unit-lapse volume commutator acts by minus one half the metric
dilation. A second commutator cancels the homogeneous kinetic part
of the Hamiltonian and differentiates the potential density.
-/
noncomputable section
namespace ADM.Quantum.Conformal
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000
open HJ NormalField


def traced (a : L) : L := (1/2:ℝ) • Z 1 a + (3/2:ℝ) • a

def force (K : Op Wave) : Op Wave :=
  (-2:ℂ) • move (move K (mult metric.v)) K + (3/2:ℂ) • K

theorem dilation_field (z : Q) :
    metricDilation.X z = (1/2:ℝ) • region.atPoint z (field 1) := by
  rw [dilation_X,read_field,map_one]
  funext j
  rcases j with _ | ⟨i,k⟩
  · exact (smul_zero (1/2:ℝ)).symm
  · change (g z).q i k = (1/2:ℝ) • (2 * 1 * (g z).q i k)
    apply eval_ext
    intro x
    simp only [map_smul,map_mul,map_ofNat,map_one,smul_eq_mul]
    ring

theorem dilation_mult (a : L) : move E (mult a) = mult ((1/2:ℝ) • Z 1 a) := by
  rw [E,shift_read]
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext z
  have h : region.calculus.value z (metricDilation.S a) =
      region.calculus.value z ((1/2:ℝ) • Z 1 a) := by
    rw [metricDilation.value,value_smul,dilation_field,map_smul,smul_eq_mul]
    exact congrArg ((1/2:ℝ) * ·) (avg_Z z 1 a).symm
  rw [mult_apply,mult_apply,h]

theorem shifted_force (N : R) (a : L) :
    move E (gravK N + mult a) + (3/2:ℂ) • (gravK N + mult a) = mult (traced a) := by
  rw [move_add,dilation_kinetic,dilation_mult,smul_add,traced,mult_add,
    mult_smul (3/2),complex_scale,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_ofNat,
    show (-3/2:ℂ) = -(3/2) by ring,
    show (-(3/2:ℂ)) • gravK N = -((3/2:ℂ) • gravK N) from neg_smul (3/2:ℂ) (gravK N)]
  abel

theorem force_potential (a : L) : force (gravK 1 + mult a) = mult (traced a) := by
  rw [force,add_move,kinetic_volume,wave_move,add_zero,smul_move,smul_smul,
    show (-2:ℂ)*(-1/2) = 1 by ring,one_smul,shifted_force]

theorem unit_H (u : Interaction) (Λ : ℝ) :
    H u Λ 1 = gravK 1 + mult (energyDensity u Λ) := by
  rw [H_base,normal,Region.normal_U,potentialDensity,map_one,one_mul]
  rfl

theorem force_energy (u : Interaction) (Λ : ℝ) :
    force (H u Λ 1) = mult (traced (energyDensity u Λ)) := by
  rw [unit_H,force_potential]

#print axioms dilation_field
#print axioms dilation_mult
#print axioms shifted_force
#print axioms force_potential
#print axioms unit_H
#print axioms force_energy
end ADM.Quantum.Conformal
