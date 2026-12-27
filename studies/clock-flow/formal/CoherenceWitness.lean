import ClockFlow.CoherenceCompression

/-! One fixed effect is fair for every output diagonal in the retained
question and has an explicit excess for the coherent controlled experiment. -/
noncomputable section
namespace ClockFlow.Coherence
open Matrix Finset Conserving Order Repeat
open Answer (dot Symmetry dot_symm dot_sub dot_scale)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {P Q R X U A B J E : Operator I} {K F : L → Operator I} {H : D → Operator I}

def witness (P U : Operator I) :=
  test (Answer.reflect (system P)) (rangeTest (actual P U))

theorem valid (p : IsStarProjection P) (u : U ∈ unitary (Operator I)) :
    effect (witness P U) :=
  effect_test (Answer.mirror (system_sharp p)) (range_sharp (actual_ok p u))

theorem null_value {Y : Operator (I × Slots)} (p : IsStarProjection P)
    (y : GroundRelation.density Y) (c : Commute (system P) Y) (U : Operator I) :
    dot Y (witness P U)=1/2 :=
  fair (Answer.mirror (system_sharp p)) y (Answer.reflect_commutes.mpr c) _

theorem probability (p : IsStarProjection P) (u : U ∈ unitary (Operator I))
    (r : GroundRelation.density R) :
    dot (archive (actual P U) R) (witness P U)=
      1-dot R ((1-gapEffect P (other U P))*(1-gapEffect P (other U P)))/2 := by
  rw [witness,archive_chance (actual_ok p u) r,on_input p u,squared p (other_sharp p u)]

theorem margin (p : IsStarProjection P) (u : U ∈ unitary (Operator I))
    (r : GroundRelation.density R) :
    1/2 + disagree P U R/2 ≤ dot (archive (actual P U) R) (witness P U) := by
  have q := other_sharp p u
  have e : effect (1-gapEffect P (other U P)) :=
    ⟨sub_nonneg.mpr (closed_le p q),sub_le_self _ (closed_pos p q)⟩
  have h := Recall.dot_mono r.1.nonneg (Recall.below e)
  rw [dot_symm R (1-_),dot_sub,dot_symm 1,dot_symm (gapEffect _ _),
    dot_max,mass,r.2,Complex.one_re] at h
  rw [probability p u r,static_reading p u r.1.nonneg]
  linarith

theorem certain (p : IsStarProjection P) (u : U ∈ unitary (Operator I))
    (r : GroundRelation.density R) (m : disagree P U R=1) :
    dot (archive (actual P U) R) (witness P U)=1 := by
  have d := archive_density (actual_ok p u) r
  have h := Recall.mass_bound d.1.nonneg (valid p u)
  rw [mass,d.2,Complex.one_re] at h
  linarith [margin p u r]

end ClockFlow.Coherence
