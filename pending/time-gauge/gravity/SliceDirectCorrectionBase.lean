import SliceDirectEinstein
import SliceCoupling

/-! # Bounded corrections of the seven generators on actual sections -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Direct
open Pair Shift Symbol
open scoped BoundedContinuousFunction Classical
variable {b : Bundle} {h : ℝ} {x : X} {R : Surface} {F : X → ℝ}
  {A : Surface → Op H} {B : Channel → Surface → Op H}
  {G : X → Fiber.Coeff}


/-- Unchanged action of the commutator on the four coordinate tests.
The bracket itself may acquire any zeroth order term. -/
def Preserves (b : Bundle) (h : ℝ) (x : X) (k : Channel)
    (U W : Module.End ℂ ↥(full b {x})) : Prop :=
  let K := gen b h (regular_one {x}) (regular_zero {x})
  let L := gen b h (regular_pulse {x} k) (regular_zero {x})
  ∀ i : TiltIndex, br (br (K + U) (L + W) - br K L)
    (Symbol.mult (stable b (horizontal 0) (Finset.mem_singleton_self x) (Pair.component i))) = 0

/-- The same operator-valued fields act on every singleton probe domain. -/
def Correction (b : Bundle) (h : ℝ)
    (A : Surface → Op H) (B : Channel → Surface → Op H) : Prop :=
  ∀ x k, ∃ U W : Module.End ℂ ↥(full b {x}),
    Acts U (fun R => (A R).toLinearMap) ∧ Acts W (fun R => (B k R).toLinearMap) ∧
      Preserves b h x k U W

theorem Correction.matches_normal (hc : Correction b h A B) (hh : h ≠ 0)
    (R : Surface) (x : X) (k : Channel) (i : TiltIndex) :
    Coupling.Matches (A R) (B k R) (pulse k x) (normal b {x} R x i) := by
  obtain ⟨U,W,hu,hw,he⟩ := hc x k
  have hx := Finset.mem_singleton_self x
  exact Coupling.normal hh (leibniz b h (regular_one {x}) (horizontal 0) hx i)
    (leibniz b h (regular_pulse {x} k) (horizontal 0) hx i) hu hw (he i) R
    (eval_surjective R (full_const b {x}))

theorem Correction.matches_graph (hc : Correction b h A B) (hh : h ≠ 0)
    (he : Models b G) (hG : ∀ x, Fiber.Bounds (G x))
    (hg : Good b.patch {x} (slopeGraph F)) (k : Channel) :
    Coupling.Matches (A (slopeGraph F)) (B k (slopeGraph F)) (pulse k x)
      (Fiber.inverse (G x) (hG x) (F x) x (tiltCovector (slope F x))
        (tiltCovector (slope F x))) :=
  Coupling.matches_tilt (he.tilt hG hg (Finset.mem_singleton_self x))
    (hc.matches_normal hh _ x k)

theorem on_constants {U : Module.End ℂ ↥(full b {x})}
    (hu : Acts U (fun R => (A R).toLinearMap)) (ψ : H) :
    (fun R => A R ψ) ∈ full b {x} := by
  let w : ↥(full b {x}) := ⟨_,full_const b {x} ψ⟩
  have he : (U w).val = fun R => A R ψ := funext fun R => hu R w
  exact he ▸ (U w).property

#print axioms Correction.matches_normal
#print axioms Correction.matches_graph
#print axioms on_constants

end Direct

end ADM.Slice
