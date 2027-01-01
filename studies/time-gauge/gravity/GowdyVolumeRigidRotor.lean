import GowdyVolumeRigid
import GowdyVolumeTwoMin

/-! # The moving physical rotor stays strictly below maximal speed after every admissible subtraction -/
noncomputable section
namespace ADM.Gowdy.VolumeRigid
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open VolumeChart VolumeCurrent VolumeUnitary ArealWindow
open scoped InnerProductSpace ENNReal

open VolumeRotor VolumeMoving VolumeVelocity
open VolumeSubtract (Cut)
open VolumeGraph (fixed)
variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ} {a b : ℝ}
local notation "L" => lattice N m δ η hbar

theorem rotor_separated (hN : 3 ≤ N) (hm : 3 ≤ m) (hη : η ≠ 0) (hh : hbar ≠ 0)
    (d : Cut (physical L)) : Separated d.model :=
  fun _ _ hab _ => VolumeTwoMin.disjoint hN hm hη hh hab d

/-- A sharp test in the signed-scale solution space. The cut may attain
the spectral minimum at every area. -/
theorem rotor_test (hN : 3 ≤ N) (hm : 3 ≤ m) (hη : η ≠ 0) (hh : hbar ≠ 0)
    (d : Cut (physical L)) {x : Kin (fixed L)} (hab : a < b) (hx : x ≠ 0) :
    ∃ u, ‖VolumeFlow.right a (VolumeFlow.slice d.model u x)‖^2 <
      ‖VolumeFlow.right b (VolumeFlow.slice d.model (u+4/3*(b-a)) x)‖^2 := by
  obtain ⟨u,hu⟩ := strict_test (canonical d.model) (fun _ => rfl)
    (rotor_separated hN hm hη hh d) hab hx
  rw [VolumeCausal.area,VolumeCausal.area] at hu
  exact ⟨u,hu⟩

theorem rotor_increment (hN : 3 ≤ N) (hm : 3 ≤ m) (hη : η ≠ 0) (hh : hbar ≠ 0)
    (d : Cut (physical L)) {x : Kin (fixed L)} (hab : a < b) (hx : x ≠ 0) :
    let D := increment (canonical d.model) a b x
    0 < (⟪x,D⟫_ℂ).re ∧ (⟪x,D⟫_ℂ).re < 4/3*(b-a) * ‖x‖^2 :=
  ⟨increment_pos _ hab hx,strict_upper _ (fun _ => rfl)
    (rotor_separated hN hm hη hh d) hab hx⟩

#print axioms rotor_separated
#print axioms rotor_test
#print axioms rotor_increment

end ADM.Gowdy.VolumeRigid
