import Formal.ClockDependence
import Formal.ClockPointerSix

/-!
Without setting independence a shared draw can reproduce all
stored replies. At six clocks any such classical reconstruction
pays a strictly positive total-variation cost for its dependence.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Bell

variable {X : Type} [Fintype X]

theorem answer_bound (a : Reply) : |sign a| ≤ 1 := by
  rcases a with _|x
  · norm_num [sign]
  cases x <;> norm_num [sign]

variable (w : Joint X) (k : ∀ i j, 0 < settings w i j)

def sampler : Conditional (Reply × Reply) w where
  mass i j z := seen i j z.1 z.2 w / settings w i j
  nn i j _ := div_nonneg (nonnegative _) (k ..).le
  total i j := by
    rw [← sum_div,Fintype.sum_prod_type]
    exact div_self (k i j).ne'
  first _ z := sign z.1
  second _ z := sign z.2
  left_bound _ _ := answer_bound _
  right_bound _ _ := answer_bound _
  agrees i j := by
    rw [corr,raw,sum_div,Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun b _ => ?_
    ring

include k in
theorem exact_table (i j : Bool) (x y : Reply) :
    (sampler w k).mass i j (x,y) * settings w i j = seen i j x y w :=
  div_mul_cancel₀ _ (k i j).ne'

local instance : Fact (2 < 6) := ⟨by decide⟩
theorem six_cost {w : Book 6 4} (t : report w)
    {Y : Type} [Fintype Y] (a : Conditional Y w) (q : Y → ℝ)
    (p : ∀ l, 0 ≤ q l) (v : ∑ l, q l = 1) :
    44789/61440000 ≤ discrepancy a.mass q := by
  have d := (le_abs_self _).trans (dependence a q p v)
  rw [six_score t] at d
  linarith

end ClockNetwork.Notebook
