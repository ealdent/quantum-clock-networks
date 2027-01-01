import SliceDual
import SlicePrincipal
import SliceHypersurface

/-! # The reference generators realize the two principal symbols -/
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

open scoped Classical
open Pair
variable {x y : X}

theorem regular_one (S : Finset X) : Regular S ℝ (1 : X → ℝ) :=
  fun _ _ => Eventually.of_forall fun _ => contDiffAt_const

theorem regular_zero (S : Finset X) : Regular S X (0 : X → X) :=
  fun _ _ => Eventually.of_forall fun _ => contDiffAt_const

theorem regular_pulse (S : Finset X) (k : Symbol.Channel) : Regular S ℝ (Symbol.pulse k) :=
  fun _ _ => Eventually.of_forall fun _ => (Symbol.pulse_smooth k).contDiffAt

namespace Reference
variable (f : Frame) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The scalar normal appearing in the unit relation is the principal
symbol of the very same differential operator that closes off shell. -/
theorem leibniz (h : ℝ) (hn : Regular S ℝ N) (A : Surface)
    (hx : x ∈ S) (i : TiltIndex) :
    Symbol.Leibniz (generator E h (Direction.deform f hn (regular_zero S)))
      (stable_coord f E A hx (component i))
      (fun R => Symbol.coefficient h N x (Dual.normal f E S R x i).toLinearMap) := by
  intro R w
  rw [generator,exact_symbol E _ _ A hx (component i) R w]
  congr 1
  by_cases hg : Good f S R
  · simp [principalValue,Dual.normal,hg,deform,Symbol.coefficient,← Complex.coe_smul,
      mul_smul,Complex.ofReal_mul]
  · simp [principalValue,Dual.normal,hg,Symbol.coefficient]

theorem rule (h : ℝ) (hn : Regular S ℝ N) (A : Surface)
    (hx : x ∈ S) (hy : y ∈ S) (i j : TiltIndex) :
    Symbol.Rule (generator E h (Direction.deform f hn (regular_zero S)))
      (stable_coord f E A hx (component i))
      (stable_coord f E A hy (component j)) h N x y
      (fun R => (Dual.normal f E S R x i).toLinearMap)
      (fun R => (Dual.normal f E S R y j).toLinearMap) :=
  ⟨leibniz f E h hn A hx i,leibniz f E h hn A hy j⟩
end Reference
#print axioms regular_one
#print axioms regular_zero
#print axioms regular_pulse
#print axioms Reference.leibniz
#print axioms Reference.rule

end ADM.Slice
