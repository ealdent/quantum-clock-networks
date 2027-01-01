import GowdyVolumeKickLimitBounds

/-! # Extensive control from a sum of local terms

The normalized drift is the sum of the second site generators. For
each generator only the two incident cells enter the commutator. This
keeps its expectation bound proportional to the number of sites. -/
noncomputable section
namespace ADM.Gowdy.VolumeKickLimit
open Filter Set VolumeProp VolumeAccel
open VolumePhase (μ)
open VolumeSites (Control CellControl Distant)
open VolumeInfluence (comm)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400

variable {N : ℕ} [NeZero N]

private theorem sum_control {R : Type} [NormedRing R] {Y : R} {d K : ℝ}
    {Z : ZMod N → R} (h : ∀ i, Control Y d (Z i) K) :
    Control Y d (∑ i, Z i) ((N:ℝ) * K) := by
  constructor
  · refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
      using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).norm)
  have he : comm (∑ i, Z i) Y = ∑ i, comm (Z i) Y := by
    simp only [VolumeInfluence.comm,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
  rw [he,mul_assoc]
  refine (norm_sum_le _ _).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
    using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).error)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {G : ZMod N × Fin 7 → E →L[ℂ] E} {Z : ZMod N → E →L[ℂ] E}
  {Y C : E →L[ℂ] E} {d K B : ℝ}

private theorem rotate_control {F : E →L[ℂ] E} (h : Control Y d F B) :
    Control Y d (Complex.I • F) B := by
  constructor
  · rw [norm_smul,Complex.norm_I,one_mul]
    exact h.norm
  rw [VolumeInfluence.comm,smul_mul_assoc,mul_smul_comm,← smul_sub,
    norm_smul,Complex.norm_I,one_mul]
  exact h.error

theorem cell_control (hz : CellControl G K Z B) (hK : 1 ≤ K)
    (hn : ∀ i, ‖G i‖ ≤ K) (hc : Distant G) (hd : 0 ≤ d)
    (hY : ∀ i, ‖comm (G i) Y‖ ≤ d) (hC : (N:ℝ)⁻¹ • C = ∑ i, Z i) :
    Control Y d C ((N:ℝ)^2 * B) ∧
    Control Y d (bracket (∑ i, G (i,2)) C) ((N:ℝ)^2 * (8*K*B)) := by
  have hn' : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hs : |(N:ℝ)| ≤ (N:ℝ) := (abs_of_pos hn').le
  have he : C = (N:ℝ) • ∑ i, Z i := by rw [← hC,smul_inv_smul₀ hn'.ne']
  have hf (i) := VolumeSites.Control.atom hK (hn i) hd (hY i)
  have hz' (j) : Control Y d (Z j) B := hz j Y d (fun k _ r _ => hf (k,r))
  rw [he,sq,mul_assoc (N:ℝ) (N:ℝ),mul_assoc (N:ℝ) (N:ℝ)]
  refine ⟨(sum_control hz').smul hs,rotate_control ?_⟩
  have hcomm (i : ZMod N) := hz.force hK hn hc hd hY (i,2)
  rw [mul_smul_comm,smul_mul_assoc,← smul_sub,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact (sum_control hcomm).smul hs

#print axioms cell_control

end ADM.Gowdy.VolumeKickLimit
