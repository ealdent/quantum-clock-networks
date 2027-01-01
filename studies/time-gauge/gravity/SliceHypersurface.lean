import SliceGenerator
import SliceJet
import SliceBracket

/-! # The complete off-shell hypersurface commutator in three spatial dimensions -/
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

theorem bracket_germ (hg : Good f S A) (hn : Regular S ℝ N) (hb : Regular S X B)
    (hm : Regular S ℝ M) (hc : Regular S X C) (x : X) (hx : x ∈ S) :
    changeAlong (deform f N B) (deform f M C) A -
      changeAlong (deform f M C) (deform f N B) A =ᶠ[𝓝 x] compose f N B M C A := by
  filter_upwards [hg x hx, hn x hx, hb x hx, hm x hx, hc x hx] with _ ha h₁ h₂ h₃ h₄
  exact deform_bracket ha.1 ha.2 h₁ h₂ h₃ h₄

/-- All lapse/shift commutators, as operators on one invariant section space.
The inverse induced metric is evaluated at the current surface. -/
theorem hypersurface (f : Frame) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B)
    (hm : Regular S ℝ M) (hc : Regular S X C) :
    let L := generator E h (Direction.deform f hn hb)
    let R := generator E h (Direction.deform f hm hc)
    L * R - R * L =
      (Complex.I * (h:ℂ)) • generator E h (Direction.compose f hn hb hm hc) :=
  generator_bracket E h _ _ _ (fun _ hg => bracket_germ hg hn hb hm hc)
#print axioms bracket_germ
#print axioms hypersurface

end ADM.Slice
