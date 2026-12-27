import Formal.ClockFiniteDialForget

/-!
Translate the most probable label to zero without changing the
label probabilities or the span of the rule. Its probability is at
least one over 745. The other labels may have either sign.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteDial
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum
theorem anchor {a : ℝ} (h : a ≠ 0) :
    ∃ (A : Type) (_ : Fintype A) (R : Rule levels a A) (k : A),
      Fintype.card A ≤ 745 ∧ Function.Injective R.time ∧ R.time k = 0 ∧
      1/745 ≤ R.prob k ∧ ∀ i j, |a| * (R.time i - R.time j) ≤ 2498098455880/10^9 := by
  obtain ⟨A,f,R,_,t,y,w⟩ := window h
  obtain ⟨k,v⟩ := R.heavy t
  norm_num at v
  refine ⟨A,f,R.translated (-R.time k),k,t,?_,add_neg_cancel _,?_,?_⟩
  · intro i j g
    exact y (add_right_cancel g)
  · change 1/745 ≤ R.prob k
    linarith only [v]
  intro i j
  change |a| * (R.time i + -R.time k - (R.time j + -R.time k)) ≤ _
  rw [add_sub_add_right_eq_sub,mul_sub]
  exact (sub_le_self _ (mul_nonneg (abs_nonneg _) (w j).1)).trans (w i).2

end ClockNetwork.FiniteDial
