import TorusShearVacBranch
import TorusShearVacRadius

/-! # The paired shear transitions are even and independent of spatial cutoff -/
noncomputable section
namespace ADM.Quantum.TorusShearVac
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open TorusQuantum (Width Mode Occ)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

open TorusQuantum (kernel shearQ shearP wavePhase radial)
open ScaleTT (Frame)
variable {S : Finset Site} {c s r x y : ℝ}

variable (b : Frame) (ρ : Width)

variable (u : TorusModuli.Chart S s c)
variable (h : Inside s u.t ((r,0,0) : Input S))

def reflection (S : Finset Site) : Mode S → ℂ := fun _ => -1

include h in
theorem invariant_germ :
    (TorusQuantum.kernel b ρ u ∘ plane (leg S) r) ∘ twist (reflection S) =ᶠ[𝓝 (origin r)]
    (TorusQuantum.kernel b ρ u ∘ plane (leg S) r) := by
  have hc : Continuous (fun z : Phase (Mode S) => (X b ρ z,Y b ρ z)) := by
    unfold X Y
    fun_prop
  have ht : Tendsto (fun z : Phase (Mode S) => (X b ρ z,Y b ρ z)) (𝓝 (origin r)) (𝓝 0) := by
    simpa [X,Y,origin] using hc.tendsto (origin r)
  have he := ht.eventually (reduced_germ u h)
  have hf : Tendsto (twist (reflection S)) (𝓝 (origin r)) (𝓝 (origin r)) :=
    by simpa using (twist_cont (reflection S)).tendsto (origin r)
  filter_upwards [he,hf.eventually he] with z hz hq
  simp only [Function.comp_apply,TorusQuantum.kernel,decode_plane,radial_plane]
  change u.H (line S r (X b ρ z) (Y b ρ z)) = reduced c r (X b ρ z) (Y b ρ z) at hz
  change u.H (line S r (X b ρ _) (Y b ρ _)) = reduced c r (X b ρ _) (Y b ρ _) at hq
  rw [hz,hq,show X b ρ (twist (reflection S) z) = -X b ρ z by simp [X,twist,reflection],
    show Y b ρ (twist (reflection S) z) = -Y b ρ z by simp [Y,twist,reflection],
    reduced_flip]
  simp [twist,reflection]

include h in
theorem shear_odd_zero {n : ℕ} (hn : Odd n) :
    raw (leg S,true) (origin r) (TorusQuantum.kernel b ρ u) n = 0 := by
  have hs : Smooth (TorusQuantum.kernel b ρ u) (origin r) := by
    have ht := (TorusQuantum.decode b ρ S).continuous.tendsto (origin r)
    rw [TorusQuantum.decode_origin] at ht
    exact (ht.eventually h.nhds).mono fun _ hh => TorusQuantum.kernel_smooth b ρ u hh
  rw [← raw_plane (leg S) r hs,raw]
  apply Bargmann.selection _ (invariant_germ b ρ u h)
  · rw [char_replicate]
    norm_num [reflection,hn.neg_one_pow]
  · exact (show ContDiffAt ℝ ∞ (TorusQuantum.kernel b ρ u) (plane (leg S) r (origin r))
      by rw [plane_origin]; exact hs.at_point).comp _ (plane_smooth _ _).contDiffAt

variable (hc : c ≠ 0) (S : Finset Site) (r : ℝ)

theorem amplitude_odd {n : ℕ} (hn : Odd n) :
    amplitude b ρ hc S r n = 0 := by
  let u := TorusQuantum.chartAt hc S r
  have hu := u.near.self_of_nhds
  change entry (TorusQuantum.kernel b ρ u) r (Multiset.replicate n (leg S)) 0 = 0
  rw [entry_repeat _ _ (TorusQuantum.kernel_origin_smooth b ρ u hu),
    shear_odd_zero b ρ u hu hn,zero_div]

theorem amplitude_empty (n : ℕ) :
    amplitude b ρ hc S r n = amplitude b ρ hc ∅ r n := by
  have he : Multiset.map (TorusQuantum.modeIn (Finset.empty_subset S)) (particles ∅ n) =
      particles S n := by rw [particles,Multiset.map_replicate]; rfl
  simpa only [he,Multiset.map_zero] using TorusQuantum.global_cutoff b ρ hc
    (Finset.empty_subset S) r (particles ∅ n) 0

theorem series_empty : series b ρ hc S r = series b ρ hc ∅ r := by
  simp only [series,amplitude_empty b ρ hc S r]

#print axioms invariant_germ
#print axioms amplitude_odd
#print axioms amplitude_empty
#print axioms series_empty

end ADM.Quantum.TorusShearVac
