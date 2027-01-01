import SliceDirectFields

/-! # Off-shell closure with induced metric varying over a continuum of histories -/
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


def atParam (b : Bundle) (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B) :
    ↥(bundleCore b S).algebra := ⟨field b h hn hb,field_mem b h hn hb⟩

def rhs (b : Bundle) (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B)
    (hm : Regular S ℝ M) (hc : Regular S X C) : ↥(bundleCore b S).algebra :=
  ⟨(Complex.I * (h:ℂ)) • composite b h hn hb hm hc,composite_mem b h hn hb hm hc⟩

def gen (b : Bundle) (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B) :
    Module.End ℂ ↥(full b S) := (bundleCore b S).act (atParam b h hn hb)

/-- The raised shift, including i h, defined directly from the geometric
right side. No quotient by the equations of motion enters this definition. -/
def raised (b : Bundle) (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B)
    (hm : Regular S ℝ M) (hc : Regular S X C) : Module.End ℂ ↥(full b S) :=
  (bundleCore b S).act (rhs b h hn hb hm hc)

theorem hypersurface (b : Bundle) (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B)
    (hm : Regular S ℝ M) (hc : Regular S X C) :
    gen b h hn hb * gen b h hm hc - gen b h hm hc * gen b h hn hb =
      raised b h hn hb hm hc := by
  apply LinearMap.ext
  intro w
  let D := bundleCore b S
  obtain ⟨z,rfl⟩ := D.rep_surjective w
  change D.act (atParam b h hn hb) (D.act (atParam b h hm hc) (D.rep z)) -
    D.act (atParam b h hm hc) (D.act (atParam b h hn hb) (D.rep z)) =
    D.act (rhs b h hn hb hm hc) (D.rep z)
  rw [D.act_rep,D.act_rep,D.act_rep,D.act_rep,D.act_rep,← map_sub]
  apply congrArg D.rep
  apply Subtype.ext
  funext r
  exact LinearMap.congr_fun (congrFun (field_bracket b h hn hb hm hc) r) (z.val r)

theorem gen_ae (b : Bundle) (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B)
    (z : ↥(bundleCore b S).D) (A : Surface) :
    ⇑((gen b h hn hb ((bundleCore b S).rep z)).val A) =ᵐ[volume]
      fun r => (-Complex.I * (h:ℂ)) •
        delta b.patch S (deform (b.chart r) N B) (z.val r).val A :=
  (bundleCore b S).act_ae (atParam b h hn hb) z A

theorem raised_ae (b : Bundle) (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B)
    (hm : Regular S ℝ M) (hc : Regular S X C) (z : ↥(bundleCore b S).D) (A : Surface) :
    ⇑((raised b h hn hb hm hc ((bundleCore b S).rep z)).val A) =ᵐ[volume]
      fun r => (Complex.I * (h:ℂ)) • (-Complex.I * (h:ℂ)) •
        delta b.patch S (compose (b.chart r) N B M C) (z.val r).val A :=
  (bundleCore b S).act_ae (rhs b h hn hb hm hc) z A
#print axioms hypersurface
#print axioms gen_ae
#print axioms raised_ae

end Direct

end ADM.Slice
