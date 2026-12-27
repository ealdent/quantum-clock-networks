import Formal.ClockMonitorEdges

/-!
Evaluate the full commutator as a form against two
arbitrary states. The two cross terms use disjoint
parts of each state, so there is no factor of two.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Selection
variable (f : Bool → ZMod d → ℝ) (b : ℝ) (k : close f b)
variable (A B : Family (ZMod d) X)
def part :=
  applyFace f X * gram (tests A B) - gram (tests A B) * applyFace f X

variable (u v : Space d X → ℂ)
theorem form_all :
    dot u (gram (tests A B) v) = ∑ p, ∑ i,
      dot (checkRow A B p u i) (checkRow A B p v i) := by
  rw [Offset.form,dot,Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

theorem weak_change : dot u (part f A B v) =
    ∑ p, delta f A B p u v .compare := by
  rw [part,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,dot_sub_r,
    apply_sym,form_all,form_all,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_sub_distrib]
  exact keep f A B p u v

theorem pair_rows (p : Choice d) :
    weight (row u p both) + weight (row u p stored) ≤ ∑ l, weight (row u p l) := by
  rw [flags_sum]
  have g (l : Flags) := weight_nn (row u p l)
  linarith only [g start,g onlyA,g onlyB,g (false,false,true),g (true,false,true),g (false,true,true)]

include k in
theorem two_rows (p : Choice d) :
    2*(delta f A B p u v .compare).re ≤
      (∑ l, weight (row u p l)) + b^2*∑ l, weight (row v p l) := by
  rw [exact_change,Complex.sub_re]
  have a := young _ (row v p stored) b _ (weight_nn _) (jump_bound f b k A B (row u p both))
  have c := young_neg (row u p stored) _ b _ (jump_bound f b k A B (row v p both))
  linear_combination a + c + pair_rows u p + b^2 * pair_rows v p

include k in
theorem graph_bound : Witness.BoundedBy (part f A B) (b^2) := by
  apply weak_bound
  intro x y
  rw [weak_change,Complex.re_sum,mul_sum,mass_split,mass_split,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun p _ => two_rows f b k A B x y p

end ClockNetwork.Monitor
