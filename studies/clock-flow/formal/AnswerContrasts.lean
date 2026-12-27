import ClockFlow.AnswerCriterion

/-! Translate the two operator scores into actual signed joint
frequencies, with the normalization of the single reference test. -/
noncomputable section
namespace ClockFlow.Answer
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {P F A B H R U W X Y Z : Operator I} {G : L → Operator I} {a b : L → Bool}
variable {J : Type*} [Fintype J] [DecidableEq J] {Q : Operator J} {K : L → Operator I}

def first (P F X : Operator I) :=
  count P F X (none,true) - count P F X (none,false)

def other (P F X : Operator I) :=
  count P F X (some true,true) - count P F X (some false,true)

theorem first_count (P F X : Operator I) :
    first P F X=(Fintype.card I:ℝ)⁻¹ * ((1/3:ℝ) * dot (reflect P) X) := by
  rw [first,count_eq,count_eq,reference_score,← mul_sub,← mul_sub]
  rfl

theorem other_count (P F X : Operator I) :
    other P F X=(Fintype.card I:ℝ)⁻¹ * ((1/3:ℝ) * dot (oddPart (reflect P) F) X) := by
  rw [other,count_eq,count_eq,second_score,← mul_sub,← mul_sub]
  rfl

theorem observed_disk [Nonempty I] (g : parent G) (p : IsStarProjection P)
    (w : Symmetry (oddPart (reflect P) F)) (a b : L → Bool) :
    (3*first P F (read G a))^2+(3*other P F (read G b))^2≤1 := by
  apply disk_necessary (a:=a) (b:=b) g (mirror p) w ((mirror p).anti F)
  · rw [first_count]
    field_simp
  rw [other_count]
  field_simp

theorem rotate_no_record [Nonempty J] (q : IsStarProjection Q) :
    ¬answers (opposite zBit Q)
      (direct zBit Q (singleOp (turn (reflect zBit) xBit))) := by
  have k := single_complete (turn_symm (mirror z_bit) x_bit bit_anti).unit
  rw [comparison_record z_bit q k]
  intro h
  have f := pull_effect k (F:=zBit) ⟨z_bit.nonneg,z_bit.le_one⟩
  obtain ⟨_,g,r⟩ := (four z_bit f).mpr h
  exact bit_no_list g _ _ (inside_iff.mpr r)

end ClockFlow.Answer
