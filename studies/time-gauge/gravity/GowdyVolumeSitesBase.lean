import GowdyVolumeRotorLattice
import GowdyVolumeGraphModel

/-! # Seven generators for the full rotor space

Index zero is a freely chosen bounded observable. We require it to commute
with the six rotor fields at other sites. No commutation between the chosen
observables themselves is needed. The two momentum entries are integrated
over a spatial cell.
-/
noncomputable section
namespace ADM.Gowdy.VolumeSites
open VolumeGraph VolumeRotor VolumeProp
open scoped InnerProductSpace
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200

structure Valid (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ)
    (Q : ZMod N → SiteOp N m) : Prop where
  norm : ∀ i, ‖Q i‖ ≤ 1
  q : ∀ i j, i ≠ j → Commute (Q i) ((lattice N m δ η hbar).q j)
  p : ∀ i j, i ≠ j → Commute (Q i) ((lattice N m δ η hbar).p j)
  ψ : ∀ i j, i ≠ j → Commute (Q i) ((lattice N m δ η hbar).ψ j)
  M : ∀ i j, i ≠ j → Commute (Q i) ((lattice N m δ η hbar).M j)
  up : ∀ i j, i ≠ j → Commute (Q i) ((lattice N m δ η hbar).up j)
  down : ∀ i j, i ≠ j → Commute (Q i) ((lattice N m δ η hbar).down j)

def X (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ)
    (Q : ZMod N → SiteOp N m) (i : ZMod N × Fin 7) : SiteOp N m :=
  let A := lattice N m δ η hbar
  match i.2.val with
  | 0 => Q i.1
  | 1 => A.q i.1
  | 2 => spacing N • A.p i.1
  | 3 => A.ψ i.1
  | 4 => spacing N • A.M i.1
  | 5 => A.up i.1
  | _ => A.down i.1

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ} {Q : ZMod N → SiteOp N m}
local notation "A" => lattice N m δ η hbar
local notation "F" => X N m δ η hbar Q

theorem X_zero (i : ZMod N) : F (i,0) = Q i := rfl


#print axioms Valid
#print axioms X
#print axioms X_zero
end ADM.Gowdy.VolumeSites
