import Formal.ClockCover

/-!
Projecting onto one wall can lose norm. The excess potential pays
at least that lost mass, even when the color multiplicity is large.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

variable {B : Type} (f : Policy (graph n) B)
variable (e : (n:ZMod q) ≠ 0)
include e

omit [NeZero q] in
theorem offset_at (c : ZMod q) (a : State (graph n) B) :
    offset f (put c a) = penalty f a := by
  have k : walls (put c a).1 = {a.1} := one _ _ e
  rw [offset,price,same_tests _ _ k,k,card_singleton,Nat.cast_one]
  change 1 + penalty f a - 1 = _
  ring

omit [NeZero q] in
theorem extra (z : Space n q B) (h : ¬ Single z.1) : 1 ≤ offset f z := by
  have d : 2 ≤ ((walls z.1).card:ℝ) := by exact_mod_cast raised e z.1 h
  rw [offset,price]; linarith [faults_nn f z]

variable [Fintype B] (u : Space n q B → ℂ)

theorem reduced_mass :
    weight u = weight (reduce u) +
      ∑ z, if Single z.1 then 0 else Complex.normSq (u z) := by
  rw [weight,sum_fibers e,weight]
  simp only [reduced_sq]

theorem reduced_le : weight (reduce u) ≤ weight u := by
  rw [reduced_mass e]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by split <;> simp [Complex.normSq_nonneg])

theorem penalty_le :
    weight u - weight (reduce u) + (∑ a, penalty f a * Complex.normSq (reduce u a)) ≤
      ∑ z, offset f z * Complex.normSq (u z) := by
  rw [reduced_mass e, add_sub_cancel_left, sum_fibers e (fun z => offset f z * Complex.normSq (u z)),
    add_comm]
  simp only [offset_at f e,reduced_sq,mul_sum]
  refine add_le_add le_rfl (sum_le_sum fun z _ => ?_)
  split
  · exact le_rfl
  next h => exact le_mul_of_one_le_left (Complex.normSq_nonneg _) (extra f e z h)

theorem contract :
    weight u - weight (reduce u) + Token.energy f (reduce u) ≤ energy f u := by
  unfold Token.energy energy Laplacian.energy
  rw [← add_assoc]
  exact add_le_add (penalty_le f e u) (div_le_div_of_nonneg_right (movement_le f e u) (by norm_num))

end ClockNetwork.Wall
