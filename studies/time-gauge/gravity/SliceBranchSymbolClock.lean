import SliceBranchSymbolBase
import SliceBranchDecodeBase

/-! # A single continuous scale calibration for two distinct launches -/
noncomputable section
namespace ADM.Slice.Branch.Geometry
open Set Filter Quantum
open Quantum.AntiWick.Infinite (AllMode)
open Quantum.AntiWick.Infinite.Packet (Labels)
open Quantum.Motion (Launch label)
open Quantum.TorusAtlas (Atlas Gauge Ball)
open Quantum.TorusAtlas.Clip (Window compact compactSet mem_compactSet compact_subset domain_iff)
open Quantum.Osgood (Detector shearX shearP shearX_canonical shearP_canonical)
open TorusSpace (eval)
open Fiber (clipped clipped_mem clipped_eq clipped_continuous)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {s c a p p₁ p₂ T ε T₁ ε₁ T₂ ε₂ t : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ γ₁ γ₂ : ℝ → TorusAtlas.State}

open Quantum.Motion.Readout (pointer pointer_cont)
open Quantum.TorusAtlas.Homogeneous (signal reading_exact)

/-- Although the decoder was introduced as a measurable choice, it is
continuous on the entire real axis for this strictly monotone pointer. -/
theorem branchScale_continuous (q : Launch u a j p T ε γ) : Continuous (branchScale q) := by
  let F : ℝ → Icc (-T) T := fun r => ⟨branchScale q r,abs_le.mp (branchScale_inside q r)⟩
  have hmon : Monotone F := by
    have hg : StrictMonoOn (pointer u a γ j) (Icc (-T) T) := by
      intro r hr t ht hrt
      have h := Signal.value_strict q (abs_le.mpr hr) (abs_le.mpr ht) hrt
      rwa [Signal.value_at (abs_le.mpr hr),Signal.value_at (abs_le.mpr ht)] at h
    exact fun _ _ h => Mesh.decode_mono q.duration.le (pointer_cont q.segment j) hg h
  have hs : Function.Surjective F := by
    intro r
    refine ⟨Signal.value u a T γ j r.val,Subtype.ext ?_⟩
    exact (Signal.decode_value q r.val).trans (clipped_eq (abs_le.mpr r.property))
  exact continuous_subtype_val.comp (hmon.continuous_of_surjective hs)

def clock (q : Launch u a j p T ε γ) (ρ : TorusQuantum.Width) : Stamp where
  read z := branchScale q (a⁻¹ * shearX ρ (z (.inl j)))
  cont := (branchScale_continuous q).comp
    (continuous_const.mul ((shearX ρ).continuous.comp (continuous_apply _)))
  inv i t z := by
    simp [AntiWick.turn,Bargmann.phase,AntiWick.Infinite.component]

theorem clock_exact (q : Launch u a j p T ε γ) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (ht : |t| ≤ T) : (clock q ρ).read (label β ρ γ t) = t := by
  have h := Signal.decode_value q t
  rw [Signal.value_at ht,clipped_eq ht,pointer,signal,reading_exact (q.clock.inside t (q.inside ht))] at h
  simp only [clock,label,shearX_canonical,branchScale]
  exact h

variable (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)

/-- The input is one canonical label. Mix the two calibrated indications
continuously in the region between the two momentum plateaus. -/
def common (ρ : TorusQuantum.Width) : Stamp where
  read z := let f := flag p₁ p₂ (shearP ρ (z (.inl j)))
            ((1+f)/2) * (clock q₁ ρ).read z + ((1-f)/2) * (clock q₂ ρ).read z
  cont := by
    have hf : Continuous (fun z : Labels => flag p₁ p₂ (shearP ρ (z (.inl j)))) :=
      (flag_continuous p₁ p₂).comp ((shearP ρ).continuous.comp
      (continuous_apply (Sum.inl j : AllMode)))
    exact (((continuous_const.add hf).div_const 2).mul (clock q₁ ρ).cont).add
      (((continuous_const.sub hf).div_const 2).mul (clock q₂ ρ).cont)
  inv i r z := by
    simp only [(clock q₁ ρ).inv i r z,(clock q₂ ρ).inv i r z]
    simp [AntiWick.turn,Bargmann.phase,AntiWick.Infinite.component]

theorem common_first (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (ht : |t| ≤ T₁) (hf : flag p₁ p₂ ((γ₁ t).2.2.1 j) = 1) :
    (common q₁ q₂ ρ).read (label β ρ γ₁ t) = t := by
  have hm : shearP ρ (label β ρ γ₁ t (.inl j)) = (γ₁ t).2.2.1 j := shearP_canonical _ _ _ _ _
  simp only [common,hm,hf,clock_exact q₁ β ρ ht]
  ring

theorem common_second (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (ht : |t| ≤ T₂) (hf : flag p₁ p₂ ((γ₂ t).2.2.1 j) = -1) :
    (common q₁ q₂ ρ).read (label β ρ γ₂ t) = t := by
  have hm : shearP ρ (label β ρ γ₂ t (.inl j)) = (γ₂ t).2.2.1 j := shearP_canonical _ _ _ _ _
  simp only [common,hm,hf,clock_exact q₂ β ρ ht]
  ring

#print axioms branchScale_continuous
#print axioms clock_exact
#print axioms common_first
#print axioms common_second
end ADM.Slice.Branch.Geometry
