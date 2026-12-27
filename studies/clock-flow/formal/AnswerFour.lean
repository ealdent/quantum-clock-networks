import ClockFlow.AnswerInequality

/-! Four unnormalized probes suffice to rule out every fixed record
when the two target effects fail to commute. -/
noncomputable section
namespace ClockFlow.Answer
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {P F A B H R U W X Y Z : Operator I} {G : L → Operator I} {a b : L → Bool}

def fits (P F A B : Operator I) :=
  dot P A = dot P (reflect P) ∧
  dot (1-P) A = dot (1-P) (reflect P) ∧
  dot F B = dot F (reflect F) ∧
  dot (reflect P * F * reflect P) B = dot (reflect P * F * reflect P) (reflect F)

theorem first_match (p : IsStarProjection P) (h : fits P F A B) :
    dot (reflect P) A=Fintype.card I := by
  rw [reference_score,h.1,h.2.1,← reference_score,(mirror p).score]

theorem second_match (p : IsStarProjection P) (f : F.IsHermitian) (h : fits P F A B) :
    dot (oddPart (reflect P) F) B=weight (oddPart (reflect P) F) := by
  rw [second_score,h.2.2.1,h.2.2.2,← second_score,(mirror p).contrast f]

theorem necessity [Nonempty I] (p : IsStarProjection P) (f : F.IsHermitian)
    (g : parent G) (h : fits P F (read G a) (read G b)) : Commute P F := by
  have u := mirror p
  have e := ellipse g u (u.odd_herm f) (u.anti F) a b
  rw [first_match p h,second_match p f h] at e
  apply reflect_commutes.mp
  apply u.compatible.mp
  rw [← weight_zero]
  by_contra z
  have m : 0 < (Fintype.card I:ℝ) * weight (oddPart (reflect P) F)^2 :=
    mul_pos (by positivity) (sq_pos_of_ne_zero z)
  linarith

def answers (P F : Operator I) :=
  ∃ G : Bool × Bool → Operator I, parent G ∧ fits P F (read G Prod.fst) (read G Prod.snd)

end ClockFlow.Answer
