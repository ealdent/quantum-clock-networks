import Formal.ClockChallengeConditional

/-!
The product of conditional probabilities telescopes along the nested
cosets. The initial coset need only have mass at most one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {n : ℕ}

theorem cancel_product (f : ℕ → ℝ) (h : ∀ k, 0 < f k) (r : ℕ) :
    (∏ k ∈ range r, f (k+1) / f k) * f 0 = f r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prod_range_succ,mul_right_comm,ih,mul_div_cancel₀ _ (h r).ne']

theorem chain (p : Law I) (g : Fin n → ℝ) (i : I) (h : 0 < p.prob i) :
    atom p 0 (p.level i) ≤ ∏ j, ratio p g j (p.level i) := by
  let f := fun k => block p g k (p.level i)
  have a : ∀ k, 0 < f k := occupied p h
  have b : f 0 ≤ 1 := p.below _ _
  have u : (∏ j, ratio p g j (p.level i)) * f 0 = f n := by
    rw [← cancel_product f a n,← Fin.prod_univ_eq_prod_range]
    rfl
  exact (at_least (g:=g) p n _).trans (u.symm.le.trans
    (mul_le_of_le_one_right (prod_nonneg fun j _ => ratio_nn p g j _) b))

end ClockNetwork.Challenge
