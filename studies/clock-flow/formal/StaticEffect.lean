import ClockFlow.StaticQuantum

/-! The randomized score is a single allowed effect whenever the given tests are allowed and that convex combination is available. -/
noncomputable section
namespace ClockFlow.StaticTest
open Finset Module Matrix Conserving
open GroundRelation (density)
open Tag (weight)
open Answer (dot)
open scoped ComplexOrder MatrixOrder
variable {T I G : Type*} [Fintype I] [DecidableEq I] {X Y R U A B : Operator I}
  {H : G → Operator I} {W : Set (Operator I)} {F : T → Operator I} {p δ : T → ℝ}
variable {P : G → Operator I}
open scoped Matrix.Norms.L2Operator
open Recall (effect)
variable {c : T → ℝ}

def orient (a : ℝ) (A : Operator I) := if 0≤a then A else 1-A

def question [Fintype T] (F : T → Operator I) (c : T → ℝ) :=
  ∑ t, |c t| • orient (c t) (F t)

theorem orient_ok (a : ℝ) (e : effect A) : effect (orient a A) := by
  rw [orient]
  split
  · exact e
  exact ⟨sub_nonneg.mpr e.2,sub_le_self _ e.1⟩

theorem commutes_with (a : ℝ) (h : Commute B A) : Commute B (orient a A) := by
  rw [orient]
  split
  · exact h
  exact (Commute.one_right B).sub_right h

theorem allowed [Fintype T] (f : ∀ t, effect (F t)) (n : ∑ t, |c t|=1) :
    effect (question F c) := by
  constructor
  · exact sum_nonneg fun t _ => smul_nonneg (abs_nonneg _) (orient_ok _ (f t)).1
  have a : (∑ t, |c t| • (1:Operator I))=1 := by rw [← sum_smul,n,one_smul]
  exact (sum_le_sum fun t _ =>
    smul_le_smul_of_nonneg_left (orient_ok _ (f t)).2 (abs_nonneg (c t))).trans_eq a

theorem respects [Fintype T] (f : ∀ t, Commute A (F t)) (c : T → ℝ) :
    Commute A (question F c) :=
  Commute.sum_right _ _ _ fun t _ => (commutes_with _ (f t)).smul_right _

theorem report (r : density R) (a : ℝ) (A : Operator I) :
    dot R (orient a A)=answer a (dot R A) := by
  rw [orient,answer]
  split
  · rfl
  rw [dot,Matrix.mul_sub,Matrix.mul_one,trace_sub,r.2,Complex.sub_re,Complex.one_re,dot]

theorem probability_score [Fintype T] (r : density R) (F : T → Operator I) (c : T → ℝ) :
    dot R (question F c)=score c (fun t => dot R (F t)) := by
  rw [Answer.dot_symm,question,← Answer.dot_sum,score]
  refine sum_congr rfl fun t _ => ?_
  rw [Answer.dot_scale,Answer.dot_symm,report r]

end ClockFlow.StaticTest
