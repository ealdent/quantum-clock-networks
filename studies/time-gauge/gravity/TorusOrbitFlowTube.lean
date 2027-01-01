import TorusOsgoodAttain
import TorusPacketOrbit
import TorusPacketUniform
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Finite-coordinate separation of compact translation trajectories -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}


def shiftLabel (θ : I → ℝ) (z : Labels) : Labels :=
  turn (AntiWick.Infinite.component 0) (θ 0) (turn (AntiWick.Infinite.component 1) (θ 1) (turn (AntiWick.Infinite.component 2) (θ 2) z))

theorem Detector.shift (A : Detector) (θ : I → ℝ) (z : Labels) :
    A.value (shiftLabel θ z) = A.value z := by
  rw [shiftLabel,A.invariant 0,A.invariant 1,A.invariant 2]

/-- The tolerance and the finite set of coordinates are chosen before
the energy threshold. A single translation must align the whole set. -/
def Tube (T : ℝ) (F : ℝ → Detector) (α : ℝ → Labels) : Prop :=
  ∀ (S : Finset AllMode) (r : ℝ), 0 < r → ∃ δ : ℝ, 0 < δ ∧
    ∀ t, |t| ≤ T → ∀ z, (F t).value z < δ →
      ∃ θ : I → ℝ, ∀ i ∈ S, dist (α t i) (shiftLabel θ z i) < r

theorem finite_coordinates {V : Set (Labels × Labels)} (h : V ∈ 𝓤 Labels) :
    ∃ (S : Finset AllMode) (r : ℝ), 0 < r ∧
      ∀ x y : Labels, (∀ i ∈ S, dist (x i) (y i) < r) → (x,y) ∈ V := by
  classical
  rw [Pi.uniformity] at h
  obtain ⟨S,hS,W,hW,eq⟩ := Filter.mem_iInf.mp h
  letI := hS.fintype
  have he (i : S) : ∃ r : ℝ, 0 < r ∧ ∀ x y : Labels,
      dist (x i) (y i) < r → (x,y) ∈ W i := by
    obtain ⟨U,hU,hu⟩ := Filter.mem_comap.mp (hW i)
    obtain ⟨r,hr,hs⟩ := Metric.uniformity_basis_dist.mem_iff.mp hU
    exact ⟨r,hr,fun x y hxy => hu (show (x i,y i) ∈ U from hs hxy)⟩
  choose r hr hsub using he
  have hsmall : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, δ < r i :=
    eventually_all.mpr fun i => (gt_mem_nhds (hr i) : {d | d < r i} ∈ 𝓝 (0:ℝ)) |>.filter_mono
      nhdsWithin_le_nhds
  have ht : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hlt⟩ := (ht.and hsmall).exists
  refine ⟨hS.toFinset,δ,hδ,fun x y hx => ?_⟩
  rw [eq]
  exact mem_iInter.mpr fun i => hsub i x y ((hx i (hS.mem_toFinset.mpr i.property)).trans (hlt i))

theorem Tube.reading (p : Tube T F α) (hc : ContinuousOn α (Icc (-T) T))
    {B : Detector} (hf : Continuous B.value) :
    Reading T F (fun _ => B) (fun t => B.value (α t)) := by
  constructor
  · exact ⟨B.cap+B.cap,fun t _ z => (abs_sub _ _).trans (add_le_add (B.bounded z) (B.bounded _))⟩
  · intro ε hε
    have hu := (isCompact_Icc.image_of_continuousOn hc).uniformContinuousAt_of_continuousAt
      B.value (fun _ _ => hf.continuousAt) (Metric.dist_mem_uniformity hε)
    obtain ⟨S,r,hr,hs⟩ := finite_coordinates hu
    obtain ⟨δ,hδ,h⟩ := p S r hr
    refine ⟨δ,hδ,fun t ht z hz => ?_⟩
    obtain ⟨θ,hθ⟩ := h t ht z hz
    have he : dist (B.value (α t)) (B.value (shiftLabel θ z)) < ε :=
      hs (α t) (shiftLabel θ z) hθ ⟨t,abs_le.mp ht,rfl⟩
    rw [B.shift,dist_comm,Real.dist_eq] at he
    exact he.le

#print axioms Tube.reading
end ADM.Quantum.Osgood
