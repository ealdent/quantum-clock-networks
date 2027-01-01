import ClockFlow.BasisSame
import ClockFlow.GroundSelect

/-! A stationary pair of registers. Each tag j labels one pure
column on the second register. All objects are specified at once. -/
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

def marked (U : Operator I) : Matrix (I × I) I ℂ :=
  Matrix.of fun a k => if a.1=k then U a.2 k else 0

def pairState (p : I → ℝ) (U : Operator I) : Operator (I × I) :=
  onlySide (marked U) (diagonal (occupations p))

theorem marked_iso (u : U ∈ unitary (Operator I)) : (marked U)ᴴ*marked U=1 := by
  ext i j : 1
  have k := congrArg (fun X : Operator I => X i j) (before u)
  by_cases h : i=j
  · subst j
    simpa [Matrix.mul_apply,Fintype.sum_prod_type,marked,ite_mul,mul_ite,
      ← Finset.ite_sum_zero] using k
  rw [one_apply_ne h,Matrix.mul_apply,Fintype.sum_prod_type]
  apply sum_eq_zero
  intro a _
  apply sum_eq_zero
  intro b _
  by_cases q : a=i
  · subst a; simp [marked,h]
  simp [marked,q]

theorem pair_density (w : ∀ j, 0≤p j) (s : ∑ j, p j=1)
    (u : U ∈ unitary (Operator I)) : density (pairState p U) := by
  apply side_density (marked_iso u)
  constructor
  · exact PosSemidef.diagonal (fun i => by simp [occupations,w])
  simp [occupations,← Complex.ofReal_sum,s]

theorem pair_entry (p : I → ℝ) (U : Operator I) (a b i j : I) :
    pairState p U (a,i) (b,j)=if a=b then U i a * p a * conj (U j a) else 0 := by
  rw [pairState,onlySide,Matrix.mul_apply,sum_eq_single a]
  · rw [mul_diagonal]
    by_cases n : a=b
    · subst b; simp [marked,occupations]
    simp [marked,Ne.symm n,n]
  · intro k _ n
    simp [mul_diagonal,marked,n.symm]
  simp

end ClockFlow.Conserving
