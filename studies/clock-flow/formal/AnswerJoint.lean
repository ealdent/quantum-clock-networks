import ClockFlow.AnswerFour

/-! Commutation suffices with a record of two bits. The joint
measurement preserves every charge preserved by the two effects. -/
noncomputable section
namespace ClockFlow.Answer
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {P F A B H R U W X Y Z : Operator I} {G : L → Operator I} {a b : L → Bool}

def chooseBit (X : Operator I) (a : Bool) := if a then X else 1-X

def pair (P F : Operator I) (v : Bool × Bool) := chooseBit P v.1 * chooseBit F v.2

theorem pick_pos (h : X ∈ Set.Icc 0 1) (b : Bool) : 0 ≤ chooseBit X b := by
  cases b
  · exact sub_nonneg.mpr h.2
  exact h.1

theorem pick_commute (h : Commute X Y) (b : Bool) : Commute X (chooseBit Y b) := by
  cases b
  · exact (Commute.one_right X).sub_right h
  exact h

theorem pair_conserves (p : Commute H P) (f : Commute H F) (v : Bool × Bool) :
    Commute H (pair P F v) :=
  (pick_commute p _).mul_right (pick_commute f _)

omit [Fintype I] in
theorem pick_total (X : Operator I) : ∑ b, chooseBit X b=1 := by
  simp [chooseBit]

theorem sign_true : sign true=1 := rfl

theorem sign_false : sign false= -1 := rfl

omit [Fintype I] in
theorem pick_sign (X : Operator I) : ∑ b, sign b • chooseBit X b=reflect X := by
  simp only [Fintype.sum_bool,chooseBit,if_true,Bool.false_eq_true,if_false,
    sign_true,sign_false,one_smul,neg_smul,reflect,two_smul]
  abel

theorem pair_parent (p : IsStarProjection P) (f : F ∈ Set.Icc 0 1) (h : Commute P F) :
    parent (pair P F) := by
  constructor
  · intro v
    apply (commute_iff_mul_nonneg (pick_pos (X:=P) ⟨p.nonneg,p.le_one⟩ v.1)
      (pick_pos f v.2)).mp
    exact (pick_commute (pick_commute h _).symm _).symm
  simp only [pair,Fintype.sum_prod_type,← Matrix.mul_sum,pick_total,Matrix.mul_one]

theorem pair_reads (P F : Operator I) :
    read (pair P F) Prod.fst=reflect P ∧ read (pair P F) Prod.snd=reflect F := by
  constructor
  · simp only [read,pair,Fintype.sum_prod_type,← smul_sum,← Matrix.mul_sum,pick_total,
      Matrix.mul_one,pick_sign]
  simp only [read,pair,Fintype.sum_prod_type,← Matrix.mul_smul,← Matrix.mul_sum,pick_sign,
    ← Matrix.sum_mul,pick_total,Matrix.one_mul]

theorem four [Nonempty I] (p : IsStarProjection P) (f : F ∈ Set.Icc 0 1) :
    answers P F ↔ Commute P F := by
  constructor
  · rintro ⟨_,g,h⟩
    exact necessity p (nonneg_iff_posSemidef.mp f.1).1 g h
  intro h
  obtain ⟨x,y⟩ := pair_reads P F
  refine ⟨_,pair_parent p f h,?_⟩
  rw [x,y]
  exact ⟨rfl,rfl,rfl,rfl⟩

end ClockFlow.Answer
