import GowdyVolumeSeamBase
import GowdyVolumeMovingSites

/-! # Reconnecting directed links of the moving-coordinate regulator

The site labels and seven generators remain fixed. Only the second
endpoint of a link may change in the two spatial differences.
-/
noncomputable section
namespace ADM.Gowdy.VolumeSeam
open VolumeGraph (P C model)
open VolumeRotor (Space SiteOp lattice)
open VolumeProp
open VolumeInfluence (comm Rate pull)
open VolumeSites (Control)
open scoped InnerProductSpace
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400
set_option maxRecDepth 3200

section
variable {R : Type} [NormedRing R] [NormedSpace ℝ R] {N : ℕ}

def movingCell (G : ZMod N × Fin 7 → R) (t : ℝ) (i j : ZMod N) : R :=
  let dq := G (j,1) - G (i,1)
  let p := G (i,2)
  let dψ := G (j,3) - G (i,3)
  let M := G (i,4)
  let up := G (i,5)
  let down := G (i,6)
  p*p + (M*down)*(down*M) + Real.exp t ^ 2 • (dq*dq + (dψ*up)*(up*dψ))

theorem movingCell_next (G : ZMod N × Fin 7 → R) (t : ℝ) (i : ZMod N) :
    movingCell G t i (i+1) = VolumeMoving.scaledCell G t i := rfl

def movingTotal [NeZero N] (G : ZMod N × Fin 7 → R) (next : ZMod N → ZMod N) (t : ℝ) :=
  ∑ i, movingCell G t i (next i)

end

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ}
local notation "A" => lattice N m δ η hbar
local notation "F" => generators N m δ η hbar

theorem movingTotal_next (t : ℝ) :
    movingTotal F (fun i => i+1) t = (N:ℝ)⁻¹ • VolumeMoving.C A t :=
  (VolumeMoving.C_sum (Q := fun _ => 0) t).symm


#print axioms movingCell
#print axioms movingCell_next
#print axioms movingTotal
#print axioms movingTotal_next
end ADM.Gowdy.VolumeSeam
