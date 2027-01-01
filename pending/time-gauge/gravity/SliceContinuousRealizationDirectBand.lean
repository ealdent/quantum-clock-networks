import SliceContinuousRealizationDirectLimit

/-! # Joint control of scalar derivatives from the smooth normal alone -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Pair Filter Sample
open Sample.Binary (site)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000
open MeasureTheory Shift Direct
namespace Realization
namespace Integral
variable {b : Bundle} {A : Surface} {S : Finset X} {N M : X → ℝ} {B C : X → X}

abbrev Band (b : Bundle) := ↥b.K

instance bandCompact (b : Bundle) : CompactSpace (Band b) :=
  isCompact_iff_compactSpace.mp b.compact

instance bandInhabited (b : Bundle) : Nonempty (Band b) := ⟨⟨_,b.inside 0⟩⟩

def index (b : Bundle) (r : ℝ) : Band b := ⟨b.p r,b.inside r⟩

theorem index_cont (b : Bundle) : Continuous (index b) :=
  b.hp.subtype_mk b.inside

def frames (b : Bundle) (ξ : Band b) : Frame := b.F ξ.val

def instrument (b : Bundle) : Readout (Band b) H := readout (index_cont b)

theorem admissible_good (ha : Admissible (frames b) A) : Good b.patch site A :=
  good ha.1 (fun ξ hξ => ha.2 ⟨ξ,hξ⟩)

theorem fixed_symbolic (T : ↥(domain b.patch S ℂ)) :
    Symbolic b S (fun _ => T.val) where
  test _ _ := T.property
  cont _ := continuousOn_const
  joint hy hg _ _ := (show Test b.patch S T.val from T.property).smooth hy hg

theorem continuous_delta (hn : Regular S ℝ N) (hb : Regular S X B)
    (T : ↥(domain b.patch S ℂ)) (A : Surface) :
    Continuous (fun ξ : Band b => delta b.patch S (deform (frames b ξ) N B) T.val A) :=
  continuousOn_iff_continuous_restrict.mp (((fixed_symbolic T).delta hn hb).cont A)

theorem raised_direction (ξ : Band b) (hn : Regular S ℝ N) (hb : Regular S X B)
    (hm : Regular S ℝ M) (hc : Regular S X C) :
    Direction b.patch S (compose (frames b ξ) N B M C) := by
  have ho := Direction.compose (Family.restrictFrame b.F b.opens b.compact ξ.property)
    hn hb hm hc
  exact ⟨@ho.smooth,@ho.first⟩

/-- The bracket gives continuity in the inverse-metric term even without
assuming joint parameter continuity of every component of the inverse. -/
theorem continuous_raised (hn : Regular S ℝ N) (hb : Regular S X B)
    (hm : Regular S ℝ M) (hc : Regular S X C)
    (T : ↥(domain b.patch S ℂ)) (A : Surface) :
    Continuous (fun ξ : Band b =>
      delta b.patch S (compose (frames b ξ) N B M C) T.val A) := by
  have H := fixed_symbolic T
  have H₁ := continuousOn_iff_continuous_restrict.mp (((H.delta hm hc).delta hn hb).cont A)
  have H₂ := continuousOn_iff_continuous_restrict.mp (((H.delta hn hb).delta hm hc).cont A)
  refine (H₂.sub H₁).congr (fun ξ => ?_)
  have hu := Bundle.point (b:=b) ξ.property hn hb
  have hw := Bundle.point (b:=b) ξ.property hm hc
  have hh := derivative_bracket ℂ hu hw (raised_direction ξ hn hb hm hc)
    (fun _ hg => bracket_germ (f:=Family.restrictFrame b.F b.opens b.compact ξ.property)
      hg hn hb hm hc)
  have he := congrArg (fun Ψ : ↥(domain b.patch S ℂ) => Ψ.val A)
    (LinearMap.congr_fun hh T)
  change _ - _ = _
  apply neg_injective
  rw [neg_sub]
  exact he

#print axioms fixed_symbolic
#print axioms continuous_delta
#print axioms continuous_raised
end Integral
end Realization
end ADM.Slice.ContinuousMeter
