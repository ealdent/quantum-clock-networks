import GowdyVolumeMovingTrial
import GowdyVolumeMovingSites
import GowdyVolumeInfluence

/-! # Influence growth at arbitrary signed scale in the moving model

All time endpoints below a common bound are allowed. The coefficient
depends on the number of sites only through the ratio of that number
to the signed scale. At zero scale the propagator uses the prescribed
zero reciprocal and the commutator does not grow.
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

private theorem rate_smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type} {G : ι → E →L[ℂ] E} {H : E →L[ℂ] E} {L : ℝ}
    (hr : Rate G H L) (a : ℝ) : Rate G (a • H) (|a| * L) := by
  intro Y d hd hY i
  have he : comm (G i) (a • H) = a • comm (G i) H := by
    rw [VolumeInfluence.comm,mul_smul_comm,smul_mul_assoc,← smul_sub]
    rfl
  have hf : comm (comm (G i) (a • H)) Y = a • comm (comm (G i) H) Y := by
    rw [he,VolumeInfluence.comm,smul_mul_assoc,mul_smul_comm,← smul_sub]
    rfl
  rw [hf,norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hr Y d hd hY i) (abs_nonneg _)

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {N : ℕ} [NeZero N] (A : VolumeGraph.Lattice N E)

theorem ham_rescale (k t : ℝ) :
    ham (model A) k t = ((N:ℝ)/k) • ham (model A) (N:ℝ) t := by
  have hN : (N:ℝ) ≠ 0 := (Nat.cast_pos.mpr (NeZero.pos N)).ne'
  rw [model_ham,model_ham,smul_smul,div_eq_mul_inv,mul_right_comm,
    mul_inv_cancel₀ hN,one_mul]
end

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ} {Q : ZMod N → SiteOp N m}
local notation "A" => lattice N m δ η hbar
local notation "F" => X N m δ η hbar Q

theorem rate (hQ : Valid N m δ η hbar Q) {t h : ℝ} (ht : t ≤ h) (k : ℝ) :
    Rate F (ham (model A) k t) (|(N:ℝ)/k| * bound m δ η hbar h) := by
  rw [ham_rescale]
  exact rate_smul (estimates hQ ht).2 _

theorem growth (hQ : Valid N m δ η hbar Q) {a b t h : ℝ} (ha : a ≤ h)
    (hb : b ≤ h) (ht : t ≤ h) (k : ℝ) (i : ZMod N × Fin 7) :
    ‖comm (F i) (VolumeInfluence.pull (model A) k a b ((N:ℝ)⁻¹ • C A t))‖ ≤
      bound m δ η hbar h * Real.exp (|(N:ℝ)/k| * bound m δ η hbar h * |b-a|) :=
  VolumeInfluence.growth (model A) k a b _ F
    (fun _ hr => rate hQ (hr.2.trans (max_le ha hb)) k) (estimates hQ ht).1 i


#print axioms ham_rescale
#print axioms rate
#print axioms growth
end ADM.Gowdy.VolumeMoving
