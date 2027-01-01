import ClockFlow.CalibrateEnergy

/-! A normalized diagonal input with distinct positive entries.
Any enumeration of the basis labels works. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {S T : Set (Operator I)} {E F W R : Operator I}
open scoped ComplexOrder
variable {J : Type*} [Fintype J] [DecidableEq J] {M N : Matrix I J ℂ}
open scoped MatrixOrder
variable {P : Type*} {f g : P → Operator I}
open GroundRelation
variable {e : I → ℝ} {x : I → ℂ} {i j : I}

def labelWeight (i : I) : ℝ := (Fintype.equivFin I i).val+1

def separated (i : I) : ℝ := labelWeight i / ∑ j : I, labelWeight j

omit [DecidableEq I] in
theorem weight_positive (i : I) : 0 < labelWeight i := by
  rw [labelWeight]
  positivity

omit [DecidableEq I] in
theorem weight_sum (I : Type*) [Fintype I] [Nonempty I] :
    0 < ∑ j : I, labelWeight j :=
  Finset.sum_pos (fun _ _ => weight_positive _) Finset.univ_nonempty

omit [DecidableEq I] in
theorem separated_injective [Nonempty I] :
    Function.Injective (occupations (separated (I:=I))) := by
  intro i j h
  have p := Complex.ofReal_injective h
  rw [separated,separated,div_left_inj' (weight_sum I).ne',labelWeight,labelWeight,
    add_left_inj] at p
  exact (Fintype.equivFin I).injective (Fin.ext (Nat.cast_injective p))

theorem separated_density (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :
    density (energy (separated (I:=I))) := by
  constructor
  · apply PosSemidef.diagonal
    intro i
    have g := div_pos (weight_positive i) (weight_sum I)
    change (0:ℂ) ≤ ↑(separated i)
    exact Complex.nonneg_iff.mpr ⟨g.le,rfl⟩
  rw [energy,Matrix.trace_diagonal]
  change (∑ i : I, (separated i : ℂ)) = 1
  rw [← Complex.ofReal_sum]
  simp only [separated,← Finset.sum_div,div_self (weight_sum I).ne',Complex.ofReal_one]

end ClockFlow.Conserving
