import GowdyVolumeSites

/-! # Reconnecting directed links of the full cyclic regulator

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

def cell (G : ZMod N × Fin 7 → R) (t : ℝ) (i j : ZMod N) : R :=
  let dq := G (j,1) - G (i,1)
  let p := G (i,2)
  let dψ := G (j,3) - G (i,3)
  let M := G (i,4)
  let up := G (i,5)
  let down := G (i,6)
  p*p + (dψ*up)*(up*dψ) + Real.exp t ^ 2 • (dq*dq + (M*down)*(down*M))

theorem cell_next (G : ZMod N × Fin 7 → R) (t : ℝ) (i : ZMod N) :
    cell G t i (i+1) = VolumeSites.scaledCell G t i := rfl

def total [NeZero N] (G : ZMod N × Fin 7 → R) (next : ZMod N → ZMod N) (t : ℝ) :=
  ∑ i, cell G t i (next i)

def Few (next : ZMod N → ZMod N) : Prop :=
  ∃ S : Finset (ZMod N), S.card ≤ 2 ∧ ∀ i, i ∉ S → next i = i+1
end

def generators (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ) :
    ZMod N × Fin 7 → SiteOp N m :=
  VolumeSites.X N m δ η hbar (fun _ => 0)

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ}
local notation "A" => lattice N m δ η hbar
local notation "F" => generators N m δ η hbar

theorem total_next (t : ℝ) :
    total F (fun i => i+1) t = (N:ℝ)⁻¹ • C A t :=
  (VolumeSites.C_sum (Q := fun _ => 0) t).symm


#print axioms cell
#print axioms cell_next
#print axioms total
#print axioms Few
#print axioms generators
#print axioms total_next
end ADM.Gowdy.VolumeSeam
