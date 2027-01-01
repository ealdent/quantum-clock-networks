import ClockFlow.RemoteDecision

/-! A conserving binary test of disagreement between visible marginals, with an error floor. -/
noncomputable section
namespace ClockFlow.Remote
open Matrix Finset Conserving
open Order (archive gram branches preserves)
open Tag (ket complete balance)
open Partition (branch unread)
open Unseen (forget common)
open Separated (remote)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D G : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {R B A : Operator I} {S : Operator (I × J)}
  {K : L → Operator I} {W : L → Operator J} {H : D → Operator I}
  {F : G → L → Operator I} {V : G → L → Operator J}

open Answer (dot dot_sub dot_symm)

theorem difference (r : GroundRelation.density R) (b : GroundRelation.density B) :
    dot R (Partition.inspect R B)-dot B (Partition.inspect R B)=Tag.weight (R-B)/2 := by
  rw [Partition.inspect_score r,Partition.inspect_score b,Tag.weight,conjTranspose_sub,
    r.1.isHermitian.eq,b.1.isHermitian.eq]
  change _ = dot (R-B) (R-B)/2
  rw [dot_sub,dot_symm R (R-B),dot_symm B (R-B),dot_sub,dot_sub,dot_symm B R]
  ring

theorem error_floor (r : GroundRelation.density R) (b : GroundRelation.density B)
    (x : ℝ) :
    Tag.weight (R-B)/4 ≤ max |dot R (Partition.inspect R B)-x| |dot B (Partition.inspect R B)-x| := by
  have m := (le_abs_self _).trans (le_max_left |dot R (Partition.inspect R B)-x|
    |dot B (Partition.inspect R B)-x|)
  have n := (neg_le_abs _).trans (le_max_right |dot R (Partition.inspect R B)-x|
    |dot B (Partition.inspect R B)-x|)
  linarith only [m,n,difference r b]

omit [DecidableEq L] in
theorem conserved (a : ∀ d, (H d).IsHermitian)
    (r : GroundRelation.density R) (c : ∀ d, Commute (H d) R)
    (h : ∀ d i, Commute (H d) (K i)) (d : D) :
    Commute (H d) (unread K R) := by
  rw [← target_gram K r.1.nonneg]
  exact ((target_charge a r c h).total a (fun d _ => a d) d).symm

omit [DecidableEq L] in
theorem signal (a : ∀ d, (H d).IsHermitian)
    (r : GroundRelation.density R) (c : ∀ d, Commute (H d) R)
    (k : ∀ s, complete (F s)) (h : ∀ s d i, Commute (H d) (F s i))
    (s t : G) (e : unread (F s) R≠unread (F t) R) :
    ∃ T, Recall.effect T ∧ (∀ d, Commute (H d) T) ∧
      dot (unread (F t) R) T < dot (unread (F s) R) T := by
  have x := density (k s) r
  have y := density (k t) r
  refine ⟨_,Partition.legal_test x y,fun d => Partition.inspect_stays
    (conserved a r c (h s) d) (conserved a r c (h t) d),?_⟩
  rw [← sub_pos,difference x y]
  exact half_pos (Tag.weight_positive.mpr (sub_ne_zero.mpr e))

end ClockFlow.Remote
