import Formal.ClockOnsetGain

/-!
Extrapolate a finite wave from an arithmetic progression.
Subtracting one rotation times the previous sample gives a
shorter wave, at the cost of at most doubling its error.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open Density Storage
variable {Y : Type} {ω : Y → ℝ} {c : Y → ℂ}

def point (T h : ℝ) (m : ℕ) := T + (m : ℝ)*h

theorem point_step (T h : ℝ) (m : ℕ) : point T h (m+1) = point T h m + h := by
  unfold point
  push_cast
  ring

theorem samples (S : Finset Y) (ω : Y → ℝ) (c : Y → ℂ) (T h : ℝ) {ε : ℝ}
    (small : ∀ m < S.card, ‖signal S ω c (point T h m)‖ ≤ ε) (m : ℕ) :
    ‖signal S ω c (point T h m)‖ ≤ gain S.card m * ε := by
  induction S using Finset.induction_on generalizing ε c m with
  | empty => simp [signal,gain]
  | @insert i S a ih =>
    rw [card_insert_of_notMem a] at small ⊢
    let F := signal (insert i S) ω c
    have d (j : ℕ) :
        F (point T h (j+1)) - F (point T h j) * rotation (ω i) h =
          signal S ω (residual ω c i h) (point T h j) := by
      rw [point_step]
      exact difference S ω c i a _ h
    have b (j : ℕ) (v : j < S.card) :
        ‖signal S ω (residual ω c i h) (point T h j)‖ ≤ 2*ε := by
      rw [← d]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,mod_one,mul_one,two_mul]
      exact add_le_add (small _ (by omega)) (small _ (by omega))
    induction m with
    | zero => rw [known (by omega),one_mul]; exact small _ (by omega)
    | succ m hprev =>
      by_cases early : m < S.card
      · rw [known (by omega),one_mul]; exact small _ (by omega)
      have w := ih _ b m
      rw [← d] at w
      rw [gain,if_neg early]
      change ‖F _‖ ≤ _
      have z := norm_add_le (F (point T h (m+1)) - F (point T h m) * rotation (ω i) h)
        (F (point T h m) * rotation (ω i) h)
      rw [sub_add_cancel,norm_mul,mod_one,mul_one] at z
      refine z.trans ((add_le_add w hprev).trans ?_)
      exact le_of_eq (by ring)

end ClockNetwork.Onset
