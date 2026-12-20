import Formal.ClockLampDecisionLevels

/-!
The target indicator and the light suffice for the simple
decoder. Even the best randomized decoder on these two bits
has exactly the same success as the reversal rule.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDecision
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial
variable {A B : Type} [Fintype A] [Fintype B]

def last (q i : A) : Bool := decide (i=q)

theorem merge_total (g : A → B) (δ : A → ℝ) :
    ∑ i, merge g δ i = ∑ j, δ j := sum_fiberwise _ g _

omit [Fintype B] in
theorem target {δ : A → ℝ} (d : ∑ i, δ i = 0) (q : A) (h : 0 ≤ δ q) :
    value (merge (last q) δ) = 1/2 + δ q := by
  have a : merge (last q) δ true = δ q := by simp [merge,last,sum_filter]
  have b : ∑ i, merge (last q) δ i = 0 := (merge_total (last q) _).trans d
  rw [Fintype.sum_bool,a] at b
  have e : merge (last q) δ false = -δ q := by linarith
  rw [value,Fintype.sum_bool,a,e,abs_neg,abs_of_nonneg h]
  ring

open Stationary Storage
variable {I X : Type} [Fintype I] [Fintype X] {K P : Operator X} {E : I → ℝ}
variable {a b : ℝ} {R : Rule E a A} {D : Bands K E} {u v : X → ℂ} {q : A}

omit [Fintype B] in
theorem reversal (h : R.separates b D P u v q) :
    let p := R.table b D P u
    let n := R.table b D P v
    value (merge (last q) (diff p n)) = 1/2 + R.prob q ∧
    IsGreatest {s | ∃ d, admissible d ∧
      score (joint (pool (last q) p)) (joint (pool (last q) n)) d = s} (1/2 + R.prob q) := by
  have e : ∑ i, diff (R.table b D P u) (R.table b D P v) i = 0 := by
    simp only [diff,sum_sub_distrib,h.2.2.1 0,sub_self]
  have f : diff (R.table b D P u) (R.table b D P v) q = R.prob q := by
    rw [diff,h.2.2.2.1,h.2.2.2.2.1,sub_zero]
  have g := target e q ((R.positive q).le.trans_eq f.symm)
  rw [f] at g
  exact ⟨g,g ▸ grouped (last q) R.total h.1 h.2.1⟩

end ClockNetwork.LampDecision
