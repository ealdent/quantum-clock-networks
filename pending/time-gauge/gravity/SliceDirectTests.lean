import SliceDirectRules
import SliceDirectConormal
import SliceEinstein

/-! # The operator metric and the generators use one common family of spacetimes -/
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
variable {G : X → Fiber.Coeff} {F : X → ℝ} {y : X}

/-- The supplied event field has the actual inverse coefficients from the
same branchwise spacetime frames, with both spacetime indices raised. -/
def Models (b : Bundle) (G : X → Fiber.Coeff) :=
  ∀ (x : X) (t r : ℝ) (i j : TiltIndex), G x t r i j =
    Dual.scalar (b.chart r) (t,x) (tiltAxis i) (tiltAxis j)

theorem Models.inverse (he : Models b G) (hG : ∀ x, Fiber.Bounds (G x))
    (x : X) (t r : ℝ) (u v : V) :
    invSymbol (hG x) t u v r = (Dual.scalar (b.chart r) (t,x) u v : ℂ) := by
  simp only [invSymbol,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply,
    smul_eq_mul,Fiber.symbol_apply,he x t r,← Complex.ofReal_mul,← Complex.ofReal_sum,scalar_sum]

theorem Models.tilt (he : Models b G) (hG : ∀ x, Fiber.Bounds (G x))
    (hg : Good b.patch S (slopeGraph F)) (hx : x ∈ S) :
    TiltUnit (Fiber.inverse (G x) (hG x) (F x) x) (Pair.slope F x)
      (normal b S (slopeGraph F) x) := by
  have hd : DifferentiableAt ℝ F x :=
    (hg.regular.smoothAt hx).fst.differentiableAt (by simp)
  rw [TiltUnit,beta,inv_eval,← map_pow,← map_neg]
  apply congrArg multiplier
  apply BoundedContinuousFunction.ext
  intro r
  have hz : jet (slopeGraph F) x ∈ (b.chart r).dom := hg.mem hx
  rw [sq,BoundedContinuousFunction.mul_apply,BoundedContinuousFunction.neg_apply,
    contraction_apply hg hx,he.inverse,Dual.scalar_graph hz hd]
  simp [sq]

def tests (b : Bundle) (h : ℝ) (F : X → ℝ) (hx : x ∈ S) (hy : y ∈ S) :
    Tests H h F x y where
  Ω := Surface
  χ := id
  o := slopeGraph F
  base := rfl
  n := normal b S
  D := full b S
  const := full_const b S
  left i := stable b (slopeGraph F) hx (Pair.component i)
  right j := stable b (slopeGraph F) hy (Pair.component j)
  H := gen b h (regular_one S) (regular_zero S)
  K k := gen b h (regular_pulse S k) (regular_zero S)
  R k := raised b h (regular_one S) (regular_zero S) (regular_pulse S k) (regular_zero S)
  one := rule b h (regular_one S) (slopeGraph F) hx hy
  pulse k := rule b h (regular_pulse S k) (slopeGraph F) hx hy
  first k i j := raised_first b h (regular_one S) (regular_zero S)
    (regular_pulse S k) (regular_zero S) (slopeGraph F) hx hy (Pair.component i) (Pair.component j)
  close k i j v := by
    rw [Symbol.br,hypersurface]

theorem Models.covers (he : Models b G) (hG : ∀ x, Fiber.Bounds (G x))
    (hh : h ≠ 0) {t : ℝ} (ht : ∀ x, jet (horizontal t) x ∈ b.patch.dom) :
    Covers b.patch t h (fun s x => Fiber.inverse (G x) (hG x) s x) := by
  refine ⟨ht,hh,?_,?_⟩
  · intro x
    apply Eventually.of_forall
    intro s u v
    rw [Fiber.inverse_apply,Fiber.inverse_apply,Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have ha : Fiber.entry (G x) (hG x) s j i = Fiber.entry (G x) (hG x) s i j := by
      rw [Fiber.entry_multiplier,Fiber.entry_multiplier]
      apply congrArg multiplier
      apply BoundedContinuousFunction.ext
      intro η
      rw [Fiber.symbol_apply,Fiber.symbol_apply,he x s η j i,he x s η i j,
        Dual.scalar_symm _ _ (tiltAxis j) (tiltAxis i)]
    rw [ha,smul_comm]
  intro x y _ F ha
  let S : Finset X := {x,y}
  have hx : x ∈ S := by simp [S]
  have hy : y ∈ S := by simp [S]
  have hg : Good b.patch S (slopeGraph F) := by
    apply Dual.good_on ha
    intro z hz
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp
  exact ⟨tests b h F hx hy,he.tilt hG hg hx,he.tilt hG hg hy⟩
#print axioms Models.inverse
#print axioms Models.tilt
#print axioms Models.covers

end Direct

end ADM.Slice
