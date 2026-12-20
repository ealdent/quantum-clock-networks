import Formal.ClockBinaryStatesConditional

/-!
Keep the two input matrices fixed. Any fixed strictly positive
priors give the same exponent, including an unbiased coin. The
lower constant may vanish as one of the priors approaches zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinaryStates
open Readout Resonance Register Offset Apparatus Grouped

open Challenge Storage
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {H P : Operator X} {n : ℕ}
variable (L : Fin n → Link H P)

structure Law (w : Bool → ℝ) : Prop where
  pos : ∀ b, 0 < w b
  total : w false + w true = 1

theorem fair : Law (fun _ => 1/2) := ⟨fun _ => by norm_num,by norm_num⟩

theorem original (s : SymmetricOp H) (q : Sharp P) (p : 0 < n) (g : Storage.independent L) :
    Law (prior L) := ⟨prior_pos L s p g,priors L q p⟩

variable (A : Plan H I) {w : Bool → ℝ}

def loss (w : Bool → ℝ) := risk w (pooled L) (reply A)

theorem loss_split (w : Bool → ℝ) :
    loss L A w = w false * miss L A false + w true * miss L A true := rfl

theorem calibrated (q : Sharp P) (a : Law (prior L)) (u : Law w)
    {ε : ℝ} (e : A.accurate P ε) : loss L A w ≤ ε := by
  rw [loss_split]
  refine (add_le_add (mul_le_mul_of_nonneg_left (miss_le L A q e (a.pos false))
    (u.pos false).le) (mul_le_mul_of_nonneg_left (miss_le L A q e (a.pos true))
      (u.pos true).le)).trans_eq ?_
  rw [← add_mul,u.total,one_mul]

theorem loss_nn (a : Law (prior L)) (u : Law w) : 0 ≤ loss L A w :=
  add_nonneg (mul_nonneg (u.pos false).le (miss_nn L A (a.pos false)))
    (mul_nonneg (u.pos true).le (miss_nn L A (a.pos true)))

def rare (w : Bool → ℝ) := min (w false) (w true)

theorem rare_pos (u : Law w) : 0 < rare w := lt_min (u.pos _) (u.pos _)

theorem compare (a : Law (prior L)) (u : Law w) :
    rare w * error L A ≤ loss L A w := by
  change rare w * loss L A (prior L) ≤ _
  rw [loss_split,loss_split,mul_add,← mul_assoc,← mul_assoc]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (miss_nn L A (a.pos false))
    exact (mul_le_of_le_one_right (rare_pos u).le
      ((le_add_of_nonneg_right (a.pos true).le).trans_eq a.total)).trans (min_le_left _ _)
  apply mul_le_mul_of_nonneg_right _ (miss_nn L A (a.pos true))
  exact (mul_le_of_le_one_right (rare_pos u).le
    ((le_add_of_nonneg_left (a.pos false).le).trans_eq a.total)).trans (min_le_right _ _)

end ClockNetwork.BinaryStates
