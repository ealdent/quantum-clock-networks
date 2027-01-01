import SliceDirectDomain

/-! # Closure of the pointwise generators on the common L² domain -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Direct
open Family MeasureTheory Pair
open scoped BoundedContinuousFunction Classical

variable {b : Bundle} {S : Finset X} {T : ℝ → Surface → ℂ}
 {N M : X → ℝ} {B C : X → X} {a h : ℝ} {x : X} {A : Surface}

/-- Every history uses one open patch. The normal and induced metric
vary with the history coordinate r. -/
def field (b : Bundle) (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B) :
    Fields b.patch S :=
  fun r => generator ℂ h (Bundle.point (b.inside r) hn hb)

theorem field_mem (b : Bundle) (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B) :
    field b h hn hb ∈ (bundleCore b S).algebra := by
  apply stays
  intro T ht ψ
  have he : (fun r => field b h hn hb r (ht.tensor ψ r)) =
      ((ht.delta hn hb).scale (-Complex.I * (h:ℂ))).tensor ψ := by
    funext r
    rw [Symbolic.tensor,map_smul]
    rfl
  rw [he]
  exact Symbolic.in_core _ _

def composite (b : Bundle) (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B)
    (hm : Regular S ℝ M) (hc : Regular S X C) : Fields b.patch S :=
  fun r => generator ℂ h (Bundle.move (Direction.compose (b.chart r) hn hb hm hc))

theorem field_bracket (b : Bundle) (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B)
    (hm : Regular S ℝ M) (hc : Regular S X C) :
    field b h hn hb * field b h hm hc - field b h hm hc * field b h hn hb =
      (Complex.I * (h:ℂ)) • composite b h hn hb hm hc := by
  funext r
  exact generator_bracket ℂ h (Bundle.point (b.inside r) hn hb) (Bundle.point (b.inside r) hm hc)
    (Bundle.move (Direction.compose (b.chart r) hn hb hm hc))
    (fun _ hg => bracket_germ (f:=b.chart r) hg hn hb hm hc)

/-- The raised shift preserves the domain with precisely the normalization
in the deformation algebra. This uses no regularity hypothesis on the
joint parameter dependence of the inverse induced metrics. -/
theorem composite_mem (b : Bundle) (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B)
    (hm : Regular S ℝ M) (hc : Regular S X C) :
    (Complex.I * (h:ℂ)) • composite b h hn hb hm hc ∈ (bundleCore b S).algebra := by
  rw [← field_bracket]
  have h₁ := field_mem b h hn hb
  have h₂ := field_mem b h hm hc
  let D := (bundleCore b S).algebra
  refine (bundleCore b S).mem_algebra.mpr fun z hz => ?_
  have hu := (bundleCore b S).mem_algebra.mp (D.mul_mem h₁ h₂) z hz
  have hv := (bundleCore b S).mem_algebra.mp (D.mul_mem h₂ h₁) z hz
  exact (bundleCore b S).D.sub_mem hu hv
#print axioms field_mem
#print axioms field_bracket
#print axioms composite_mem

end Direct

end ADM.Slice
