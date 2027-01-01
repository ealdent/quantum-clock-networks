import GowdyVolumeMovingCell

/-! # Exact identification with the ordered local polynomial -/
noncomputable section
namespace ADM.Gowdy.VolumeMoving
open VolumeGraph (fixed spacing spacing_pos square square_sa square_inner square_smul diff)
open VolumeProp
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200
open VolumeRotor (Space SiteOp lattice)
open VolumeSites (X Valid CellControl Distant)
open VolumeInfluence (comm Rate)

open VolumeRotor (p_sa M_sa q_sa ψ_sa up_sa down_sa)
variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ} {Q : ZMod N → SiteOp N m}
local notation "A" => lattice N m δ η hbar
local notation "F" => X N m δ η hbar Q

private theorem clear_diff (f : ZMod N → SiteOp N m) (i : ZMod N) :
    spacing N • diff f i = f (i+1) - f i :=
  smul_inv_smul₀ (spacing_pos N).ne' _

private theorem clear_cell (t : ℝ) (i : ZMod N) :
    spacing N ^ 2 • VolumeGraph.cell (adjust A t) t i =
      square (spacing N • (A).p i) +
        square ((A).down i * (spacing N • (A).M i)) +
      Real.exp t ^ 2 • (square ((A).q (i+1) - (A).q i) +
        square ((A).up i * ((A).ψ (i+1) - (A).ψ i))) := by
  rw [cell_adjust,kinetic,potential,smul_add,smul_add,smul_comm (spacing N ^ 2) (Real.exp t ^ 2),
    smul_add,← square_smul,← square_smul,← square_smul,← square_smul,
    ← mul_smul_comm,← mul_smul_comm,clear_diff,clear_diff]

theorem scaledCell_eq (t : ℝ) (i : ZMod N) :
    scaledCell F t i = spacing N ^ 2 • VolumeGraph.cell (adjust A t) t i := by
  rw [clear_cell]
  simp only [square,star_mul,star_smul,star_trivial,star_sub,
    (p_sa δ η hbar i).star_eq,(M_sa δ η hbar i).star_eq,
    (q_sa δ η hbar i).star_eq,(q_sa δ η hbar (i+1)).star_eq,
    (ψ_sa δ η hbar i).star_eq,(ψ_sa δ η hbar (i+1)).star_eq,
    (up_sa δ η hbar i).star_eq,(down_sa δ η hbar i).star_eq]
  rfl

theorem C_sum (t : ℝ) : (N:ℝ)⁻¹ • C A t = ∑ i, scaledCell F t i := by
  have hs : (N:ℝ)⁻¹ * (2*Real.pi*spacing N) = spacing N ^ 2 := by
    unfold spacing
    rw [div_eq_mul_inv]
    ring
  rw [C,VolumeGraph.C,smul_smul,hs,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => (scaledCell_eq t i).symm



#print axioms scaledCell_eq
#print axioms C_sum
end ADM.Gowdy.VolumeMoving
