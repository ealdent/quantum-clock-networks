import ChernTopSmooth
import WeightLabels
import InvariantSpatial

/-! # Scalar-weighted volume as an integrated top-weight label

The representative is chosen only up to equality of integrated functionals.
After a spatial shift its scalar dependence is unchanged, while the
smearing acquires the negative directional derivative.
-/
noncomputable section
namespace ADM.Quantum.Chern
open TorusSpace Wheeler HJ
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 200000

def Top (a : L) : Prop := ∃ (N : R) (u : Interaction),
  Smooth u.val ∧ ofLabel a = ofLabel (smearedVolume N * u.val)

theorem top_matter (u : Interaction) (N : R) : Top (smearedVolume N * u.val) :=
  ⟨N,u,smooth_interaction u,rfl⟩

theorem top_volume (N : R) : Top (smearedVolume N) := by
  have e : (Interaction.const 1).val = 1 := map_one (algebraMap ℝ L)
  simpa only [e,mul_one] using top_matter (Interaction.const 1) N

theorem top_potential (u : Interaction) (Λ : ℝ) (N : R) (h : Smooth u.val) :
    Top (smearedVolume N * (u.plus (Interaction.const (2*Λ))).val) :=
  ⟨N,u.plus (Interaction.const (2*Λ)),h.plus (smooth_const (2*Λ)),rfl⟩

theorem top_potential_all (u : Interaction) (Λ : ℝ) (N : R) :
    Top (smearedVolume N * (u.plus (Interaction.const (2*Λ))).val) :=
  top_potential u Λ N (smooth_interaction u)

theorem Top.eigen {a : L} (ha : Top a) : Weight.Eigen a (3/2) := by
  obtain ⟨N,u,_,he⟩ := ha
  unfold Weight.Eigen
  rw [he]
  exact Weight.matter_eigen u N

theorem shift_matter (X : Vec R) (N : R) (u : Interaction) :
    shiftAt X (ofLabel (smearedVolume N * u.val)) =
      ofLabel (smearedVolume (-(chart.dir X N)) * u.val) := by
  rw [shiftAt_label,ofLabel_eq]
  intro z
  have h := volume_flow z (N * region.read z u.val) X
  have du := Invariant.scalar_transport u X z
  rw [map_zero,zero_add] at du
  rw [← tangent_X,volume_value,← region.euler,smearedVolume,Region.velocity_mul,
    Region.velocity_const,zero_mul,zero_add,Region.read_const,Electric.Chart.dir_mul,
    ← map_neg,← sub_eq_zero,← map_sub] at h
  rw [(tangent X).value]
  change pairing (region.mom z (smearedVolume N * u.val)) ((tangent X).X z) =
    avg (region.read z (smearedVolume (-(chart.dir X N)) * u.val))
  rw [← region.euler,← sub_eq_zero,← map_sub]
  refine Eq.trans (congrArg avg ?_) h
  simp only [smearedVolume,Region.velocity_mul,Region.velocity_const,Region.read_const,
    map_mul,read_v,du]
  ring

theorem Top.shift (X : Vec R) {a : L} (h : Top a) : Top ((tangent X).S a) := by
  obtain ⟨N,u,hu,he⟩ := h
  refine ⟨-(chart.dir X N),u,hu,?_⟩
  rw [← shiftAt_label,he,shift_matter]

#print axioms top_matter
#print axioms top_volume
#print axioms top_potential
#print axioms top_potential_all
#print axioms Top.eigen
#print axioms shift_matter
#print axioms Top.shift
end ADM.Quantum.Chern
