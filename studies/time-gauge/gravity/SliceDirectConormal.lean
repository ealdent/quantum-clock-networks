import SliceDirectNormal
import SliceFiberBase

/-! # Graph conormal and inverse as functions of the history coordinate -/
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

open Shift
def normalSymbol (b : Bundle) (S : Finset X) (A : Surface) (x : X) (i : TiltIndex) :
    ℝ →ᵇ ℂ := realSymbol (fun r => nAt b S A x i (b.p r))
    ((nAt_cont b S A x i).comp_continuous b.hp b.inside) (nAt_bound b S A x i)

def contraction (b : Bundle) (S : Finset X) (A : Surface) (x p : X) : ℝ →ᵇ ℂ :=
  ∑ i, (component i (tiltCovector p) : ℂ) • normalSymbol b S A x i

theorem contraction_apply (hg : Good b.patch S A) (hx : x ∈ S) (p : X) (r : ℝ) :
    contraction b S A x p r = (covector p ((b.chart r).n (jet A x)) : ℂ) := by
  rw [contraction,BoundedContinuousFunction.sum_apply,← Dual.row_graph, Dual.row_apply]
  simp only [BoundedContinuousFunction.smul_apply,smul_eq_mul,normalSymbol,realSymbol_apply,
    nAt,if_pos (And.intro hg hx),Complex.ofReal_sum,Complex.ofReal_mul]
  rfl

theorem beta (b : Bundle) (S : Finset X) (A : Surface) (x p : X) :
    tiltBeta p (normal b S A x) = multiplier (contraction b S A x p) := by
  rw [← Pair.conormal,contraction]
  simp only [map_sum,map_smul]
  simp only [Complex.coe_smul]
  rfl

theorem scalar_sum (f : Frame) (y u v : V) :
    (∑ i, ∑ j, component i u * (component j v *
      Dual.scalar f y (tiltAxis i) (tiltAxis j))) = Dual.scalar f y u v := by
  have he := congrArg₂ (fun a b => Dual.scalar f y a b) (Dual.expand u) (Dual.expand v)
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm (component _ u) (component _ v)]
  simpa only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    Finset.mul_sum,smul_eq_mul] using he

def invSymbol {G : Fiber.Coeff} (hg : Fiber.Bounds G) (t : ℝ) (u v : V) : ℝ →ᵇ ℂ :=
  ∑ i, ∑ j, (component i u : ℂ) • (component j v : ℂ) • Fiber.symbol G hg t i j

theorem inv_eval {G : Fiber.Coeff} (hg : Fiber.Bounds G) (t : ℝ) (x : X) (u v : V) :
    Fiber.inverse G hg t x u v = multiplier (invSymbol hg t u v) := by
  rw [Fiber.inverse_apply,invSymbol]
  simp only [map_sum,map_smul]
  simp only [Complex.coe_smul,Fiber.entry_multiplier]
#print axioms contraction_apply
#print axioms beta
#print axioms scalar_sum
#print axioms inv_eval

end Direct

end ADM.Slice
