import ClockFlow.BasisTag

/-! The pair has the two experimental distributions as its marginals
and commutes with every additive charge, allowing arbitrary diagonal tag charges. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {x : I → ℂ} {i j : I} {e : L → I → ℂ}
open GroundRelation Finset
open scoped ComplexOrder
variable {p : I → ℝ}

theorem pair_left (u : U ∈ unitary (Operator I)) (p : I → ℝ) (a b : I) :
    ∑ i, pairState p U (a,i) (b,i)=diagonal (occupations p) a b := by
  by_cases h : a=b
  · subst b
    have k : ∑ i, U i a * conj (U i a)=1 := by
      simp_rw [Complex.mul_conj,← Complex.ofReal_sum,column_sum u,Complex.ofReal_one]
    simp only [pair_entry,if_true,diagonal_apply_eq,occupations]
    simp_rw [mul_right_comm (U _ a) (p a:ℂ),← sum_mul,k,one_mul]
  simp [pair_entry,h]

theorem pair_right (U : Operator I) (p : I → ℝ) (i j : I) :
    ∑ a, pairState p U (a,i) (a,j)=channel U (diagonal (occupations p)) i j := by
  simp [pair_entry,channel,Matrix.mul_apply,diagonal_apply,occupations]

theorem pair_stationary (a : allowed (charges e) U) (p : I → ℝ) (x : I → ℂ) (l : L) :
    Commute (diagonal (fun z : I × I => x z.1+e l z.2)) (pairState p U) := by
  apply diagonal_test.mpr
  rintro ⟨k,i⟩ ⟨m,j⟩ n
  have b : k=m := by by_contra t; simp [pair_entry,t] at n
  subst m
  have q := diagonal_test.mp (a.2 l).symm
  have r : U i k≠0 := by intro h; simp [pair_entry,h] at n
  have s : U j k≠0 := by intro h; simp [pair_entry,h] at n
  exact congrArg (x k+·) ((q _ _ r).trans (q _ _ s).symm)

theorem pair_probability (U : Operator I) (p : I → ℝ) (i j : I) :
    (pairState p U (j,i) (j,i)).re = p j*Complex.normSq (U i j) := by
  rw [pair_entry,if_pos rfl,mul_comm (U i j),mul_assoc,Complex.mul_conj,
    ← Complex.ofReal_mul,Complex.ofReal_re]

theorem pair_disagreement (U : Operator I) (s : ∑ j, p j=1) :
    1-∑ j, (pairState p U (j,j) (j,j)).re = different p U := by
  simp_rw [pair_probability,different,mul_sub,mul_one,sum_sub_distrib,s]

end ClockFlow.Conserving
