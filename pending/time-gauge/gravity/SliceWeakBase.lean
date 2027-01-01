import SliceCountable
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Weak and strong operator derivatives on a common Hilbert space -/
noncomputable section
namespace ADM.Slice
open Set Filter Pair
open scoped Topology InnerProduct InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {t : ℝ} {Y : ℝ → Op E} {V : Op E}

def WeakRate (Y : ℝ → Op E) (V : Op E) (t : ℝ) : Prop :=
  ∀ x y : E, HasDerivAt (fun s => ⟪x,Y s y⟫_ℂ) ⟪x,V y⟫_ℂ t

def StrongRate (Y : ℝ → Op E) (V : Op E) (t : ℝ) : Prop :=
  ∀ x : E, HasDerivAt (fun s => Y s x) (V x) t

theorem StrongRate.weak (h : StrongRate Y V t) : WeakRate Y V t := by
  intro x y
  exact ((innerSL ℂ x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (h y)

theorem strongRate_of_deriv (h : HasDerivAt Y V t) : StrongRate Y V t := by
  intro x
  exact ((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem WeakRate.unique {W : Op E} (h : WeakRate Y V t) (k : WeakRate Y W t) : V = W := by
  apply ContinuousLinearMap.ext
  intro y
  exact ext_inner_left ℂ fun x => (h x y).unique (k x y)

variable [CompleteSpace E]

/-- The commutator with a fixed bounded test is weakly differentiable.
No product rule for two variable weakly differentiable factors is used. -/
theorem WeakRate.bracket (h : WeakRate Y V t) (B : Op E) :
    WeakRate (fun s => B * Y s - Y s * B) (B * V - V * B) t := by
  intro x y
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,inner_sub_right]
  simpa only [ContinuousLinearMap.adjoint_inner_left] using
    (h ((B†) x) y).fun_sub (h x (B y))

#print axioms StrongRate.weak
#print axioms strongRate_of_deriv
#print axioms WeakRate.unique
#print axioms WeakRate.bracket
end ADM.Slice
