import ClockFlow.AnswerWitness

/-! A single six-outcome measurement on the reference implements
all four probes. The unused labels are retained. -/
noncomputable section
namespace ClockFlow.Answer
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {P F A B H R U W X Y Z : Operator I} {G : L → Operator I} {a b : L → Bool}

abbrev Label := Option Bool × Bool

def lens (P F : Operator I) : Option Bool → Operator I
  | none => P
  | some true => F
  | some false => reflect P * F * reflect P

def probe (P F : Operator I) (l : Label) :=
  (1/3:ℝ) • chooseBit (lens P F l.1) l.2

theorem lens_effect (p : IsStarProjection P) (f : F ∈ Set.Icc 0 1) (k : Option Bool) :
    lens P F k ∈ Set.Icc 0 1 := by
  rcases k with _|(_|_)
  · exact ⟨p.nonneg,p.le_one⟩
  · have m := pull_effect (single_complete (mirror p).unit) f
    simpa only [lens,pull,Fintype.sum_unique,singleOp,(mirror p).herm.eq] using m
  exact f

theorem reference_parent (p : IsStarProjection P) (f : F ∈ Set.Icc 0 1) :
    parent (fun l => (probe P F l)ᵀ) := by
  constructor
  · intro l
    apply transpose_pos
    rw [nonneg_iff_posSemidef]
    exact (nonneg_iff_posSemidef.mp (pick_pos (lens_effect p f l.1) l.2)).smul
      (by norm_num : (0:ℝ) ≤ 1/3)
  rw [← Matrix.transpose_sum,Fintype.sum_prod_type]
  simp only [probe,← smul_sum,pick_total,sum_const,card_univ,Fintype.card_option,
    Fintype.card_bool]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  norm_num

theorem probe_conserves (p : Commute H P) (f : Commute H F) (l : Label) :
    Commute H (probe P F l) := by
  have u : Commute H (reflect P) :=
    (p.smul_right (2:ℝ)).sub_right (Commute.one_right H)
  have m : Commute H (lens P F l.1) := by
    rcases l with ⟨_|(_|_),_⟩
    · exact p
    · exact (u.mul_right f).mul_right u
    exact f
  exact (pick_commute m _).smul_right _

end ClockFlow.Answer
