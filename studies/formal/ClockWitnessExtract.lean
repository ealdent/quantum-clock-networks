import Formal.ClockWitnessReadback

/-!
Project an eigenstate of the additive operator onto any
clock eigenvector. The extracted memory vector has to carry
the complementary energy, including across degenerate sectors.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y K : Type} [Fintype X] [Fintype Y] [Fintype K] [DecidableEq K]

open scoped ComplexConjugate
variable (F : Operator X) (H : Operator Y) (A : Family K X)
variable (u : X × Y → ℂ) (i : K)

omit [Fintype K] [Fintype Y] in
theorem extract_memory (y : Y) :
    dot (A.vec i) (fun x => H (fun z => u (x,z)) y) = H (extract A u i) y := by
  have h : extract A u i = expand (fun x z => u (x,z)) (fun x => conj (A.vec i x)) := rfl
  rw [h,expand_eq,map_sum,sum_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul]

omit [Fintype K] [Fintype Y] in
theorem complement (s : SymmetricOp F) {r a : ℝ}
    (e : Eigen (joined F H) r u) (h : Eigen F a (A.vec i)) :
    Eigen H (r-a) (extract A u i) := by
  funext y
  have k := congrArg (fun v => dot (A.vec i) (fun x => v (x,y)))
    (show joined F H u = _ from e)
  change dot (A.vec i) (F (fun x => u (x,y)) + fun x => H (fun z => u (x,z)) y) =
    dot (A.vec i) ((r:ℂ) • fun x => u (x,y)) at k
  rw [Selection.dot_add_r,dot_after s a _ h,extract_memory,Selection.dot_scale_r] at k
  rw [Pi.smul_apply,smul_eq_mul,Complex.ofReal_sub,sub_mul]
  exact eq_sub_of_add_eq' k

omit [Fintype K] in
theorem separate (s : SymmetricOp H) (v w : Y → ℂ) {b c : ℝ}
    (g : Eigen H b v) (k : Eigen H c w) (p : b ≠ c) : dot v w = 0 := by
  have h := (dot_after s b v g w).symm
  rw [show H w = _ from k,Selection.dot_scale_r] at h
  exact (mul_eq_zero.mp ((sub_mul (b:ℂ) c (dot v w)).trans (sub_eq_zero.mpr h))).resolve_left
    (sub_ne_zero.mpr (Complex.ofReal_injective.ne p))

end ClockNetwork.Witness
