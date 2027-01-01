import ClockFlow.RecallPlane

/-! A binary label with all mass on one alternative. The chosen
reader can miss that label by any specified amount. -/
noncomputable section
namespace ClockFlow.Recall
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {a b c d x y e f : ℝ} {P F : Qubit}

def probe (F : Qubit) (i : Bool) := if i then F else 0
def polar (F : Qubit) (i : Bool) := if i then F else 1-F
def memory (e b : ℝ) := probe (spin (1-2*e) b)

theorem parent_polar (p : IsStarProjection P) : parent (polar P) := by
  refine ⟨?_,?_⟩
  · intro i
    cases i
    · exact p.one_sub.nonneg
    exact p.nonneg
  simp [polar]

theorem check_probe (h : effect F) (i : Bool) : effect (probe F i) := by
  cases i
  · exact ⟨le_rfl,zero_le_one⟩
  exact h

theorem memory_valid (h : (1-2*e)^2+b^2=1) :
    source (memory e b) (spin (1-2*e) b) := by
  refine ⟨?_,by simp [memory,probe],spin_mass _ _⟩
  intro i
  cases i
  · exact le_rfl
  exact (spin_proj h).nonneg

theorem memory_error (e b : ℝ) : error (memory e b) (polar north)=e := by
  simp only [error,score,Fintype.sum_bool,memory,probe,polar,
    if_true,if_false,Bool.false_eq_true,show ∀ A : Qubit, dot 0 A=0 from
      fun A => by simp [dot],north,spin_dot]
  ring

theorem sharp_root (p : IsStarProjection P) : CFC.sqrt P=P := by
  have h := CFC.sqrt_mul_self P p.nonneg
  rwa [show P*P=P from p.isIdempotentElem] at h

theorem trial (e b : ℝ) (F : Qubit) :
    score (memory e b) (probe F)-score (snapshot (polar north) (spin (1-2*e) b)) (probe F)=
    dot (spin (1-2*e) b) F-(1-e)*dot north F := by
  have k (A : Qubit) : dot A 0=0 := by simp [dot]
  simp only [score,Fintype.sum_bool,memory,probe,polar,if_true,Bool.false_eq_true,
    if_false,k,add_zero,snapshot,rebuild,channel,sharp_root north_proj,
    show northᴴ=north from north_proj.isSelfAdjoint,north_part]
  have h : (1+(1-2*e))/2=1-e := by ring
  rw [h,dot_scale]

end ClockFlow.Recall
