import SliceSampling
import SliceSampleAction
import SliceDirectBracket

/-! # Finite sampling of the 3+1 geometric normal and shift generators -/
noncomputable section
namespace ADM.Slice.Sample
open MeasureTheory Pair
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {S : Finset X} {N M : X → ℝ} {B C : X → X}
  {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Each sample is a generator on the same frame patch, with its own history
label. The coefficient operators need not be projections. -/
def gen (b : Direct.Bundle) (P : ι → Op E) (r : ι → ℝ)
    (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B) :
    Module.End ℂ ↥(domain b.patch S E) :=
  ∑ i, post b.patch S (P i) * generator E h (Direct.Bundle.point (b.inside (r i)) hn hb)

/-- Independently sample the right-hand side of the geometric deformation
law, including its factor iℏ. The composition uses the metric at each sample. -/
def raised (b : Direct.Bundle) (P : ι → Op E) (r : ι → ℝ)
    (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B)
    (hm : Regular S ℝ M) (hc : Regular S X C) : Module.End ℂ ↥(domain b.patch S E) :=
  ∑ i, post b.patch S (P i) * ((Complex.I * (h:ℂ)) •
    generator E h (Direct.Bundle.move (Direction.compose (b.chart (r i)) hn hb hm hc)))

variable (b : Direct.Bundle) (P : ι → Op E) (r : ι → ℝ)
  (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B) (hm : Regular S ℝ M) (hc : Regular S X C)

theorem gen_apply (Ψ : ↥(domain b.patch S E)) :
    gen b P r h hn hb Ψ = ∑ i, post b.patch S (P i)
      (generator E h (Direct.Bundle.point (b.inside (r i)) hn hb) Ψ) := by
  rw [gen,LinearMap.sum_apply]
  rfl

theorem raised_apply (Ψ : ↥(domain b.patch S E)) :
    raised b P r h hn hb hm hc Ψ = ∑ i, post b.patch S (P i) ((Complex.I * (h:ℂ)) •
      generator E h (Direct.Bundle.move (Direction.compose (b.chart (r i)) hn hb hm hc)) Ψ) := by
  rw [raised,LinearMap.sum_apply]
  rfl

/-- Ordered products retain the two coefficient operators in their actual
order, including for noncommuting compressed effects. -/
theorem gen_mul_apply (Ψ : ↥(domain b.patch S E)) :
    (gen b P r h hn hb * gen b P r h hm hc) Ψ =
      ∑ i, ∑ j, post b.patch S (P i * P j)
        (generator E h (Direct.Bundle.point (b.inside (r i)) hn hb)
          (generator E h (Direct.Bundle.point (b.inside (r j)) hm hc) Ψ)) := by
  rw [Module.End.mul_apply,gen_apply,gen_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← post_generator]
  rfl

#print axioms gen_apply
#print axioms raised_apply
#print axioms gen_mul_apply
end ADM.Slice.Sample
