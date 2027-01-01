import SliceSecond

/-! # Cancellation of all second variations on the common domain -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : Frame} {S : Finset X} {A : Surface} {F H : Surface → E}
  {Y Z : ℝ → Surface} {U W : Surface → Surface}
  {N M : X → ℝ} {B C : X → X}

def changeAlong (U W : Surface → Surface) (A : Surface) : Surface :=
  speed (U ∘ line A (W A)) 0

theorem Direction.change (hu : Direction f S U) (hw : Direction f S W) (hg : Good f S A) :
    Regular S V (changeAlong U W A) :=
  (hu.smooth (Plot.line hg.regular (hw.regular hg) 0) (by simpa using hg)).velocity

theorem Regular.sub {d e : Surface} (hd : Regular S V d) (he : Regular S V e) :
    Regular S V (d - e) := by
  intro x hx
  filter_upwards [hd x hx,he x hx] with _ h k
  exact h.sub k

theorem Test.double (h : Test f S F) (hu : Direction f S U) (hw : Direction f S W)
    (hg : Good f S A) :
    ADM.Slice.delta f S U (ADM.Slice.delta f S W F) A =
      deriv (fun s => vary F (line A (W A) s) (U A)) 0 + vary F A (changeAlong W U A) := by
  have hl := Plot.line hg.regular (hu.regular hg) 0
  have h₀ : Good f S (line A (U A) 0) := by simpa using hg
  rw [delta_at hg,vary,(delta_near hl h₀ W F).deriv_eq]
  simpa only [Function.comp_apply,line_zero,line_speed,changeAlong] using
    h.expand hl (hw.smooth hl h₀) h₀

theorem Test.commutator (h : Test f S F) (hu : Direction f S U) (hw : Direction f S W)
    (hg : Good f S A) :
    ADM.Slice.delta f S U (ADM.Slice.delta f S W F) A -
    ADM.Slice.delta f S W (ADM.Slice.delta f S U F) A =
      -vary F A (changeAlong U W A - changeAlong W U A) := by
  rw [h.double hu hw hg,h.double hw hu hg,
    h.linear_sub hg (hu.change hw hg) (hw.change hu hg),
    h.symmetric hg (hw.regular hg) (hu.regular hg)]
  abel
#print axioms Direction.change
#print axioms Regular.sub
#print axioms Test.double
#print axioms Test.commutator

end ADM.Slice
