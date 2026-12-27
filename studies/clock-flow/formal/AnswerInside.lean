import ClockFlow.AnswerLabels

/-! Both signed answers can be tested on the same fixed source.
The holder of the proposed table has no access to the reference label. -/
noncomputable section
namespace ClockFlow.Answer
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {P F A B H R U W X Y Z : Operator I} {G : L → Operator I} {a b : L → Bool}

def count (P F X : Operator I) (l : Label) :=
  dot (state (bell I)) (X ⊗ₖ (probe P F l)ᵀ)

def oneState (P F A B : Operator I) :=
  count P F A (none,true) = count P F (reflect P) (none,true) ∧
  count P F A (none,false) = count P F (reflect P) (none,false) ∧
  count P F B (some true,true) = count P F (reflect F) (some true,true) ∧
  count P F B (some false,true) = count P F (reflect F) (some false,true)

theorem count_eq (P F X : Operator I) (l : Label) :
    count P F X l=(Fintype.card I:ℝ)⁻¹ *
      ((1/3:ℝ) * dot (chooseBit (lens P F l.1) l.2) X) := by
  rw [count,witness,probe,dot_scale]

theorem count_iff [Nonempty I] (P F X Y : Operator I) (l : Label) :
    count P F X l=count P F Y l ↔
      dot (chooseBit (lens P F l.1) l.2) X=dot (chooseBit (lens P F l.1) l.2) Y := by
  rw [count_eq,count_eq,mul_right_inj' (by positivity),mul_right_inj' (by norm_num)]

theorem inside_iff [Nonempty I] : oneState P F A B ↔ fits P F A B := by
  simp only [oneState,count_iff]
  rfl

theorem one_state_test [Nonempty I] (p : IsStarProjection P) (f : F ∈ Set.Icc 0 1) :
    (∃ G : Bool × Bool → Operator I, parent G ∧
      oneState P F (read G Prod.fst) (read G Prod.snd)) ↔ Commute P F := by
  simp only [inside_iff]
  exact four p f

theorem recorded [Nonempty I] (p : IsStarProjection P) (f : F ∈ Set.Icc 0 1)
    (g : parent G) (h : oneState P F (read G a) (read G b)) :
    Commute P F :=
  necessity p (nonneg_iff_posSemidef.mp f.1).1 g (inside_iff.mp h)

theorem count_conserves (p : Commute H P) (f : Commute H F) (x : Commute H X) (l : Label) :
    Commute (balance H H) (X ⊗ₖ (probe P F l)ᵀ) :=
  preserve_charge x (probe_conserves p f _)

end ClockFlow.Answer
