import SliceSampleTransfer

/-! # Asymptotic closure for unsharp history cells on all promoted sections -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Sample
open Pair Shift Hardy
variable {S : Finset X} {N M : X → ℝ} {B C : X → X}
  {ι : Type*} [Fintype ι] {b : Direct.Bundle}
  {P : ι → Op H} {Q : ι → Op Space}
  {Z : ℕ → ↥(domain b.patch S Space)} {Ψ : ↥(domain b.patch S H)}
  (r : ι → ℝ) (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B)
  (hm : Regular S ℝ M) (hc : Regular S X C)
variable [MeasurableSpace ι] [MeasurableSingletonClass ι]
  (tag : ℝ → ι) (hg : Measurable tag)

def unsharp (i : ι) : Op Space := compress embed (Cell.proj tag hg i)

omit [Fintype ι] in
theorem near (i : ι) : Approx (unsharp tag hg i) (Cell.proj tag hg i) :=
  Cell.proj_approx tag hg i

/-- The coefficients in the sampled right side use a single compression.
The ordered products on the left each use two. -/
def anomaly (b : Direct.Bundle) : Module.End ℂ ↥(domain b.patch S Space) :=
  (gen b (unsharp tag hg) r h hn hb * gen b (unsharp tag hg) r h hm hc -
    gen b (unsharp tag hg) r h hm hc * gen b (unsharp tag hg) r h hn hb) -
    raised b (unsharp tag hg) r h hn hb hm hc

theorem Approaches.closure (hz : Approaches Z Ψ) :
    Approaches (fun n => anomaly r h hn hb hm hc tag hg b (Z n)) 0 := by
  have ha := ((hz.apply_pair r h hn hb hm hc (near tag hg)).diff
    (hz.apply_pair r h hm hc hn hb (near tag hg))).diff
    (hz.apply_raised r h hn hb hm hc (near tag hg))
  rw [← LinearMap.sub_apply,proj_hypersurface,sub_self] at ha
  exact ha

theorem boosted_closure (Φ : ↥(domain b.patch S H)) (p : Probe b.patch S) :
    Tendsto (fun n => p.read Space (anomaly r h hn hb hm hc tag hg b
      (promote b.patch S n Φ))) atTop (𝓝 0) :=
  ((promoted Φ).closure r h hn hb hm hc tag hg).vanish p

#print axioms near
#print axioms Approaches.closure
#print axioms boosted_closure

end Sample

end ADM.Slice
