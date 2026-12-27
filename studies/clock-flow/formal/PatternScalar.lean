import ClockFlow.PatternExistence

/-! Lift each probability to a scalar times identity. Every branch
leaves the normalized data unchanged and respects every conserved charge. -/
noncomputable section
namespace ClockFlow.Schedule
open Matrix Finset Conserving Tag Order Cube
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J D : Type*} [Fintype J] [DecidableEq J]
  {A B U : Finset J} {i : J} {C : Finset J → Prop}
  {x y : Bits J} {a : ℝ}
variable [Fintype I] [DecidableEq I] {w : Bits J → Bits J → ℝ}
  {E : D → Operator I}

def idle (I : Type*) [DecidableEq I] (w : Bits J → Bits J → ℝ) (x y : Bits J) :=
  Real.sqrt (w x y) • (1:Operator I)

theorem idle_word (b : balanced w) (x y : Bits J) :
    effects (idle I w) x y=w x y • (1:Operator I) := by
  rw [effects,idle,conjTranspose_smul,conjTranspose_one,star_trivial,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,
    Real.sq_sqrt (b.1 x y).le,Matrix.one_mul]

theorem idle_full (I : Type*) [Fintype I] [DecidableEq I] (b : balanced w) :
    completeAt (idle I w) := by
  intro x
  change ∑ y, effects (idle I w) x y=1
  simp_rw [idle_word b,← sum_smul,b.2.1,one_smul]

omit [Fintype J] [DecidableEq J] in
theorem idle_conserves (w : Bits J → Bits J → ℝ) (E : D → Operator I) :
    neutralAt E (idle I w) :=
  fun _ _ _ => (Commute.one_left _).smul_left _

theorem idle_channel (b : balanced w) (x y : Bits J) (R : Operator I) :
    channel (idle I w x y) R=w x y • R := by
  rw [channel,idle,conjTranspose_smul,conjTranspose_one,star_trivial,
    Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,
    smul_smul,← sq,Real.sq_sqrt (b.1 x y).le]

theorem idle_mean (b : balanced w) (x : Bits J) (R : Operator I) :
    ∑ y, channel (idle I w x y) R=R := by
  simp_rw [idle_channel b,← sum_smul,b.2.1,one_smul]

end ClockFlow.Schedule
