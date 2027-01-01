import GowdyVolumeBlockCore
import GowdyVolumeOperatorFlow
import GowdyVolumeSpanModulate

/-! # Independence of the reference volume

A translated chart changes the input by a phase modulation. This
preserves both the multiplication graph and its packet core, so the
target generator is independent of the choice of initial volume.
-/
noncomputable section
namespace ADM.Gowdy.VolumeBlock
open History Filter Set MeasureTheory
open VolumeFlow VolumeTrace VolumeCurrent
open scoped ComplexConjugate
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open VolumeCrossing (byVolume)
open VolumeSpan (modulate_times modulate_band)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : ℝ → Kin E ≃ₗᵢ[ℂ] H) {y z : H}

def Covariant : Prop :=
  ∀ c d : ℝ, ∀ x : Kin E, J c (byVolume.U c d x) = J d x

theorem independent (h : Covariant J) (c d : ℝ) : transported (J c) = transported (J d) := by
  have hl (r s : ℝ) : transported (J r) ≤ transported (J s) := by
    apply LinearPMap.le_of_le_graph
    rintro ⟨a,b⟩ hab
    obtain ⟨u,v,hu,rfl,rfl⟩ := (graph_exists (J r)).mp hab
    rw [← h s r u,← h s r v]
    exact (mapped_iff (J s)).mpr (modulate_times (s-r) hu)
  exact le_antisymm (hl c d) (hl d c)

theorem same_packets (h : Covariant J) (c d : ℝ) : packets (J c) = packets (J d) := by
  have hl (r s : ℝ) : packets (J r) ≤ packets (J s) := by
    intro a ha
    obtain ⟨x,⟨p,hp,R,hR,hx,hb⟩,rfl⟩ := (packet_exists (J r)).mp ha
    rw [← h s r x]
    exact (mapped_packets (J s)).mpr ⟨byVolume.U s r p,modulate_times (s-r) hp,
      R,hR,modulate_band (s-r) hx,modulate_band (s-r) hb⟩
  exact le_antisymm (hl c d) (hl d c)

theorem velocity (h : Covariant J) (c : ℝ) {x w : Kin E} (hx : TimesK x w) :
    HasDerivAt (fun t => J t x) ((-Complex.I) • J c w) c := by
  have ht := VolumeFlow.compose (J c).toLinearIsometry.toContinuousLinearMap
    ((VolumeOperator.volume_iff c).mp hx)
  change HasDerivAt (fun t => J c (byVolume.U c t x)) (J c ((-Complex.I) • w)) c at ht
  rw [map_smul,show (fun t => J c (byVolume.U c t x)) = fun t => J t x from
    funext fun t => h c t x] at ht
  exact ht

theorem generator_iff (h : Covariant J) (c : ℝ) :
    (y,z) ∈ (transported (J c)).graph ↔
      HasDerivAt (fun t => J t ((J c).symm y)) ((-Complex.I) • z) c := by
  rw [graph_iff]
  have ht : TimesK ((J c).symm y) ((J c).symm z) ↔
      HasDerivAt (fun t => J t ((J c).symm y)) ((-Complex.I) • J c ((J c).symm z)) c :=
    VolumeOperator.velocity_iff (fun t => (J t).toLinearIsometry) c
      (neg_ne_zero.mpr Complex.I_ne_zero) (by rw [map_neg,Complex.conj_I])
      (fun _ _ hw => velocity J h c hw)
  rwa [LinearIsometryEquiv.apply_symm_apply] at ht

theorem generator_domain [CompleteSpace E] [CompleteSpace H] (h : Covariant J) (c : ℝ) :
    y ∈ (transported (J c)).domain ↔
      DifferentiableAt ℝ (fun t => J t ((J c).symm y)) c := by
  rw [domain_iff]
  exact (VolumeOperator.differentiable_iff (fun t => (J t).toLinearIsometry) c
    (neg_ne_zero.mpr Complex.I_ne_zero) (by rw [map_neg,Complex.conj_I])
    (fun _ _ hw => velocity J h c hw)).symm

#print axioms Covariant
#print axioms independent
#print axioms same_packets
#print axioms velocity
#print axioms generator_iff
#print axioms generator_domain

end ADM.Gowdy.VolumeBlock
