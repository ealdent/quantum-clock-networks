import GowdyVolumeSitesCell

/-! # Exact expansion of the two full lattice generators

In the wave generator divided by N the factor on every cell is the
square of the spatial spacing. It cancels the two density or derivative
factors. All ordered products retain their original order.
-/
noncomputable section
namespace ADM.Gowdy.VolumeSites
open VolumeGraph VolumeRotor VolumeProp
open scoped InnerProductSpace
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200
open VolumeInfluence (comm Rate)

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ} {Q : ZMod N → SiteOp N m}
local notation "A" => lattice N m δ η hbar
local notation "F" => X N m δ η hbar Q

private theorem clear_diff (f : ZMod N → SiteOp N m) (i : ZMod N) :
    spacing N • diff f i = f (i+1) - f i :=
  smul_inv_smul₀ (spacing_pos N).ne' _

private theorem clear_cell (t : ℝ) (i : ZMod N) :
    spacing N ^ 2 • cell A t i =
      square (spacing N • (A).p i) +
        square ((A).up i * ((A).ψ (i+1) - (A).ψ i)) +
      Real.exp t ^ 2 • (square ((A).q (i+1) - (A).q i) +
        square ((A).down i * (spacing N • (A).M i))) := by
  rw [cell,staticPart,movingPart,smul_add,smul_add,smul_comm (spacing N ^ 2) (Real.exp t ^ 2),
    smul_add,← square_smul,← square_smul,← square_smul,← square_smul,
    ← mul_smul_comm,← mul_smul_comm,clear_diff,clear_diff]

theorem scaledCell_eq (t : ℝ) (i : ZMod N) :
    scaledCell F t i = spacing N ^ 2 • cell A t i := by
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
  rw [C,smul_smul,hs,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => (scaledCell_eq t i).symm

theorem ham_sum (t : ℝ) : ham (model A) (N:ℝ) t = ∑ i, hamCell F t i := by
  change P A + (N:ℝ)⁻¹ • C A t = _
  rw [C_sum (Q := Q),P,Finset.smul_sum,← Finset.sum_add_distrib]
  rfl


#print axioms scaledCell_eq
#print axioms C_sum
#print axioms ham_sum
end ADM.Gowdy.VolumeSites
