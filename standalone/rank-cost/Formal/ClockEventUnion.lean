import Formal.ClockEventSignal

/-!
For any finite alphabet a correctly reported label
always gives a correct membership decision. Bound the
false positives and negatives directly by positivity
of the remaining effects.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus
variable {K : Type} [DecidableEq K]
variable (L : Model d X Y) (r : Y → ℂ) (h : weight r = 1)
variable (M : K → Operator (Space d X × Y)) (ε : ℝ)
variable (g : ∀ S : Finset K, usable L (∑ i ∈ S, M i) ε)
def answer (S : Finset K) := outcome L (∑ i ∈ S, M i) r

theorem disjoint_union (i : K) (S : Finset K) (p : Choice d) (k : i ∉ S) :
    answer L r M (insert i S) p = outcome L (M i) r p + answer L r M S p := by
  rw [answer,sum_insert k,answer,outcome,outcome,outcome,mean,mean,mean,
    LinearMap.add_apply,Selection.dot_add_r,Complex.add_re]

include g h
theorem yes_rate (i : K) (S : Finset K) (p : Choice d) (k : i ∈ S) :
    outcome L (M i) r p ≤ answer L r M S p := by
  have e := disjoint_union L r M i (S.erase i) p (notMem_erase _ _)
  rw [insert_erase k] at e
  rw [e]
  exact le_add_of_nonneg_right (range_of L r _ (g _).1 h p).1

theorem no_rate (i : K) (S : Finset K) (p : Choice d) (k : i ∉ S) :
    answer L r M S p ≤ 1 - outcome L (M i) r p := by
  have e := (range_of L r _ (g (insert i S)).1 h p).2
  change answer L r M (insert i S) p ≤ _ at e
  rw [disjoint_union L r M i S p k] at e
  linarith

end ClockNetwork.Event
