import SliceAdmissibleMarks
import SliceAdmissibleEmbed

/-! # A fixed readout on actual spacelike torus lifts -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace LocalAction
open ContinuousMeter Pair Endpoint.TwoSite
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : Ω → Frame} {D : Readout Ω E} {z : Jet}
  {h : ℝ}
open Torus
variable {δ : Deck}

omit [CompactSpace Ω] in
theorem Torus.U.data (H : SmoothFamily F) (hper : Periodic F δ) : ClassData (U F δ) F :=
  ⟨fun _ ha => ha.1,fun _ ha => ha.2.2,
    fun _ ha _ hp hP => stays H hper ha hp hP,fun _ ha => approach H hper ha 0⟩

omit [CompactSpace Ω] in
theorem Torus.EU.data (H : SmoothFamily F) (hper : Periodic F δ) : ClassData (EU F δ) F :=
  ⟨fun _ ha => ha.1.1,fun _ ha => ha.1.2.2,
    fun _ ha _ hp hP => EU.stays H hper ha hp hP,fun _ ha => EU.approach H hper ha 0⟩

theorem Torus.U.classify (H : SmoothFamily F) (hper : Periodic F δ)
    (ξ₀ : Ω) (hh : h ≠ 0) (hp : Paired (U F δ) F D h) (r : Marks (U F δ) F D h) :
    r.Exact ↔ Sharp (U F δ) F D :=
  r.classify (U.data H hper) H ξ₀ hh hp

theorem Torus.EU.classify (H : SmoothFamily F) (hper : Periodic F δ)
    (ξ₀ : Ω) (hh : h ≠ 0) (hp : Paired (EU F δ) F D h) (r : Marks (EU F δ) F D h) :
    r.Exact ↔ Sharp (EU F δ) F D :=
  r.classify (EU.data H hper) H ξ₀ hh hp
#print axioms Torus.U.data
#print axioms Torus.EU.data
#print axioms Torus.U.classify
#print axioms Torus.EU.classify

end LocalAction

end ADM.Slice
