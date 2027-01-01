import GowdyVolumeMovingNormalize

/-! # Uniform full-space influences in the moving-coordinate model

The drift vanishes, so the normalized interaction is itself the
Hamiltonian at scale N. One constant controls the two required estimates.
-/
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

def bound (m : ℕ) (δ η hbar h : ℝ) :=
  let K := VolumeSites.size m δ η hbar
  8*K*cellBound K h

theorem bound_nonneg (m : ℕ) (δ η hbar h : ℝ) :
    0 ≤ bound m δ η hbar h := by
  have hK : 0 ≤ VolumeSites.size m δ η hbar :=
    le_trans zero_le_one (VolumeSites.one_le_size _ _ _ _)
  have hC := cellBound_nonneg hK h
  dsimp only [bound]
  positivity

private theorem operator_bounds {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {N : ℕ} [NeZero N] {K t h : ℝ} {G : ZMod N × Fin 7 → E →L[ℂ] E}
    (hK : 1 ≤ K) (hn : ∀ i, ‖G i‖ ≤ K) (hc : Distant G) (ht : t ≤ h) :
    (∀ i, ‖comm (G i) (∑ j, scaledCell G t j)‖ ≤ 8*K*cellBound K h) ∧
    Rate G (∑ j, scaledCell G t j) (8*K*cellBound K h) := by
  refine ⟨(scaledControl G K ht).bound hK hn hc,?_⟩
  intro Y d hd hY i
  exact ((scaledControl G K ht).force hK hn hc hd hY i).error

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ} {Q : ZMod N → SiteOp N m}
local notation "A" => lattice N m δ η hbar
local notation "F" => X N m δ η hbar Q

theorem estimates (hQ : Valid N m δ η hbar Q) {t h : ℝ} (ht : t ≤ h) :
    (∀ i, ‖comm (F i) ((N:ℝ)⁻¹ • C A t)‖ ≤ bound m δ η hbar h) ∧
    Rate F (ham (model A) (N:ℝ) t) (bound m δ η hbar h) := by
  rw [model_ham,C_sum (Q := Q)]
  exact operator_bounds (VolumeSites.one_le_size _ _ _ _) hQ.size_bound hQ.distant ht

theorem bounds (m : ℕ) [NeZero m] (δ η hbar h : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (N : ℕ) [NeZero N] (Q : ZMod N → SiteOp N m), Valid N m δ η hbar Q →
      ∀ t : ℝ, t ≤ h →
        (∀ i, ‖comm (X N m δ η hbar Q i) ((N:ℝ)⁻¹ • C (lattice N m δ η hbar) t)‖ ≤ B) ∧
        Rate (X N m δ η hbar Q) (ham (model (lattice N m δ η hbar)) (N:ℝ) t) B :=
  ⟨bound m δ η hbar h,bound_nonneg m δ η hbar h,fun _ _ _ hQ _ ht => estimates hQ ht⟩


#print axioms bound
#print axioms bound_nonneg
#print axioms estimates
#print axioms bounds
end ADM.Gowdy.VolumeMoving
