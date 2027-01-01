import ClockFlow.CompareBinary

/-! Two equally probable branches in different decompositions of the
same maximally mixed qubit. Their validation is another binary basis. -/
noncomputable section
namespace ClockFlow.Recall
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {a b c d x y e f : ℝ} {P F : Qubit}

def neutralBit := (1/2:ℝ) • (1:Qubit)
def pairSpin (a b : ℝ) (i : Bool) := (1/2:ℝ) • polar (spin a b) i

theorem spin_other (a b : ℝ) : 1-spin a b=spin (-a) (-b) := by
  rw [sub_eq_iff_eq_add',spin_sum]

theorem valid_pair (h : a^2+b^2=1) : source (pairSpin a b) neutralBit := by
  refine ⟨?_,?_,?_⟩
  · intro i
    exact smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) ((parent_polar (spin_proj h)).1 i)
  · rw [show (∑ i, pairSpin a b i)=(1/2:ℝ) • ∑ i, polar (spin a b) i from
      Finset.smul_sum.symm,(parent_polar (spin_proj h)).2]
    rfl
  norm_num [neutralBit,mass,trace_smul,Complex.smul_re]

theorem pair_score (a b c d : ℝ) :
    score (pairSpin a b) (polar (spin c d))=(1+a*c+b*d)/2 := by
  simp only [score,Fintype.sum_bool,pairSpin,polar,if_true,Bool.false_eq_true,if_false,
    spin_other,dot_scale,spin_dot]
  ring

theorem pair_error (e b : ℝ) :
    error (pairSpin (1-2*e) b) (polar north)=e := by
  rw [error,north,pair_score]
  ring

theorem pair_mass (a b : ℝ) (i : Bool) : mass (pairSpin a b i)=1/2 := by
  have t (x y : ℝ) : mass ((1/2:ℝ) • spin x y)=1/2 := by
    rw [← dot_max,dot_scale,dot_max,spin_mass,mul_one]
  cases i
  · change mass ((1/2:ℝ) • ((1:Qubit)-spin a b))=1/2
    rw [spin_other,t]
  exact t _ _

end ClockFlow.Recall
