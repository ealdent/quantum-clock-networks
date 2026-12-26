import Formal.ClockInterveneFrontierLoss

/-! Linear lower bounds on the miss rate on rectangular spectra, with equality at reciprocal false-positive levels. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
def penalty (n : ℕ) (α : ℝ) : ℝ :=
  n*((n:ℝ)+1)*(1-(2*(n:ℝ)+1)*α/3)

theorem add_term (n : ℕ) (α : ℝ) :
    penalty (n+1) α = penalty n α + 2*((n:ℝ)+1)*(1-((n:ℝ)+1)*α) := by
  rw [penalty,penalty,Nat.cast_add,Nat.cast_one]
  ring

theorem line (n : ℕ) (α : ℝ) : penalty n α ≤ 2*lost α n := by
  induction n with
  | zero => simp [penalty,lost]
  | succ n ih =>
    rw [add_term,lost,sum_range_succ]
    conv_rhs => rw [mul_add]
    apply add_le_add ih
    rw [missed,Nat.cast_add,Nat.cast_one,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (min_le_right _ _) _) (by positivity)

theorem line_eq (n : ℕ) (α : ℝ) (q : 0 ≤ α) (u : n*α ≤ 1) :
    penalty n α = 2*lost α n := by
  induction n with
  | zero => simp [penalty,lost]
  | succ n ih =>
    rw [Nat.cast_succ] at u
    rw [add_term,lost,sum_range_succ,mul_add,ih (by nlinarith),lost,missed,
      Nat.cast_add,Nat.cast_one,min_eq_right u]
    ring

variable {a b n : ℕ}

theorem supporting (p : n < a) (q : n < b) (α : ℝ) :
    penalty n α ≤ a*(b:ℝ)*(1 - curve (ladder a b) α) := by
  rw [split_loss p q]
  exact (line n α).trans (le_add_of_nonneg_right
    (sum_nonneg fun _ _ => miss_nonneg _ _))

theorem partial_ladder (p : n < a) (q : n < b) {α : ℝ}
    (z : 0 ≤ α) (u : n*α ≤ 1) (v : 1 ≤ ((n:ℝ)+1)*α) :
    a*(b:ℝ)*(1 - curve (ladder a b) α) = penalty n α := by
  rw [split_loss p q,line_eq n α z u]
  apply add_eq_left.mpr
  refine sum_eq_zero fun i w => ?_
  rw [mem_range] at w
  have t : n+1 ≤ multiplicity a b (n+i) := by unfold multiplicity; omega
  have b : (n:ℝ)+1 ≤ multiplicity a b (n+i) := by exact_mod_cast t
  rw [missed,min_eq_left (v.trans (mul_le_mul_of_nonneg_right b z)),sub_self,mul_zero]
end Frontier

end ClockNetwork.Intervene.Visibility
