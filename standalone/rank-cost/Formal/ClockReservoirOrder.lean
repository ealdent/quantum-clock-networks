import Formal.ClockReservoirSandwich

/-!
Turn bounds with an additive constant into a genuine
two-sided asymptotic statement. A fixed positive interval
of score errors is part of the conclusion.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

def inverse_order (F : ℝ → ℝ) :=
  ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧
    ∀ ε, 0 < ε → ε ≤ δ → c / ε ≤ F ε ∧ F ε ≤ C / ε

theorem order_of_bounds (F : ℝ → ℝ) {A B U : ℝ} (a : 0 < A) (b : 0 ≤ B)
    (w : ∀ ε, 0 < ε → ε ≤ 1 → A/ε - B ≤ F ε ∧ F ε ≤ U/ε) :
    inverse_order F := by
  let δ := min 1 (A/(2*(B+1)))
  refine ⟨A/2,max 1 U,δ,by positivity,lt_of_lt_of_le one_pos (le_max_left _ _),
    by unfold δ; positivity,?_⟩
  intro ε x y
  obtain ⟨p,q⟩ := w ε x (y.trans (min_le_left _ _))
  refine ⟨le_trans ?_ p,q.trans (div_le_div_of_nonneg_right (le_max_right _ _) x.le)⟩
  have m := (le_div_iff₀ (show 0 < 2*(B+1) by positivity)).mp
    (y.trans (min_le_right _ _))
  rw [le_sub_iff_add_le]
  field_simp
  linarith only [x,m]

end ClockNetwork.Reservoir
