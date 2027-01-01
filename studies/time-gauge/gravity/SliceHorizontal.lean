import SliceDressed
import SliceReference
import SliceEinstein
import TorusSharpGenerator

/-! # A connected family of reference surfaces with the Einstein lapse and shift -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open Set Filter Dressed
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Motion.Moving (Segment)
open Quantum.TorusUnitary (Path)
open Quantum.Sharp.Free (path U_eq_packet)
open Quantum.AntiWick.Infinite (neutral)
open Quantum.Osgood (packetState)
open Einstein (segmentFrame segment_jet)
attribute [local instance] Quantum.TorusUnitary.Path.realE

variable {s c a ε T h r t : ℝ} {u : Atlas s c} {b : Gauge u}
  {γ : ℝ → Quantum.TorusAtlas.State} {S : Finset X} {x : X}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : Path E}

theorem Einstein.horizontal_plot (S : Finset X) (t : ℝ) : Plot S horizontal t := by
  intro _ _
  exact Eventually.of_forall fun _ => contDiffAt_id

theorem Einstein.horizontal_good (b : Gauge u) (q : Segment u a T ε γ)
    (ht : |t| ≤ T) (S : Finset X) :
    Good (segmentFrame b q) S (horizontal t) :=
  fun _ _ => Eventually.of_forall fun y => ⟨(horizontal_smooth t).contDiffAt,segment_jet b q ht y⟩

theorem Einstein.horizontal_connected (b : Gauge u) (q : Segment u a T ε γ)
    (hr : |r| ≤ T) (ht : |t| ≤ T) (S : Finset X) :
    Connected (segmentFrame b q) S (horizontal r) (horizontal t) := by
  apply Relation.EqvGen.rel
  refine ⟨horizontal,r,t,rfl,rfl,?_⟩
  intro z hz
  have h : z ∈ Icc (-T) T := uIcc_subset_Icc (abs_le.mp hr) (abs_le.mp ht) hz
  exact ⟨horizontal_plot S z,horizontal_good b q (abs_le.mpr h) S⟩

theorem Einstein.reference (b : Gauge u) (q : Segment u a T ε γ)
    (ht : |t| ≤ T) (hh : h ≠ 0) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Pair.Covers (segmentFrame b q) t h (Dual.inverse (segmentFrame b q) E) ∧
    OnBox (Dual.inverse (segmentFrame b q) E) (Dual.metric (segmentFrame b q) E) t :=
  ⟨Reference.covers E hh (segment_jet b q ht),Reference.onBox E (segment_jet b q ht)⟩
#print axioms Einstein.horizontal_plot
#print axioms Einstein.horizontal_good
#print axioms Einstein.horizontal_connected
#print axioms Einstein.reference

end ADM.Slice
