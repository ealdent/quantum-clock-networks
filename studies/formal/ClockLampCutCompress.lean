import Formal.ClockLampCutApproximation

/-!
Preserve the same cut while reducing the whole rule to at most
745 distinct outcomes. The reward is linear in the probabilities
because the decision at each actual time is fixed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampCut
open Readout Resonance Register Offset Apparatus Grouped

open LampOrder LampOrbit LampLimit LampDecision FiniteDial Spectrum Storage Onset
variable {A Y : Type} [Fintype A] [Fintype Y] {a d z δ : ℝ}
variable {R : Rule levels a A} {D : Rule levels a (A ⊕ Y)}
open Stationary Reservoir
variable {X : Type} [Fintype X] {F K P : Operator X} {b : ℝ}
variable (B : Bands K levels) (W : HiddenBit.Twins F K P b)

def reward (a : ℝ) (early : Bool) (θ t : ℝ) :=
  let M := choice P (flag (policy early θ t))
  mean M (Stationary.flow B a b t W.u) - mean M (Stationary.flow B a b t W.v)

theorem average (R : Rule levels a A) (early : Bool) (θ : ℝ) :
    accuracy B W R early θ = 1/2+(∑ k, R.prob k*reward B W a early θ (R.time k))/2 := by
  rw [accuracy,success,LampCut.formula]
  simp only [contribution,Rule.table,group,reward,mul_sub]

theorem compress (R : Rule levels a A) (early : Bool) {θ : ℝ} (m : Margin R θ z d) :
    ∃ (Y : Type) (_ : Fintype Y) (D : Rule levels a Y),
      Small D z ∧ Margin D θ z d ∧ accuracy B W R early θ ≤ accuracy B W D early θ := by
  obtain ⟨Y,y,D,c,l,j,f⟩ := sparse_rule R (reward B W a early θ)
  have k (i : Y) : D.time i < z ∧ Clear θ d (D.time i) := by
    obtain ⟨r,g⟩ := l i
    rw [← g]
    exact m.2 r
  refine ⟨Y,y,D,⟨j,c,fun i => (k i).1⟩,⟨m.1,k⟩,?_⟩
  rw [average,average]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right f (by norm_num))

end ClockNetwork.LampCut
