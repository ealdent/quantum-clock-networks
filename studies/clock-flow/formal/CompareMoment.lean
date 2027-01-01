import ClockFlow.CompareVariance
import Mathlib.Algebra.QuadraticDiscriminant

/-! The common mixed second moment anchors both candidate accounts.
The discriminant covers the boundary where a variance vanishes. -/
noncomputable section
namespace ClockFlow.Recall
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {A B X Y M N R S F E : Operator I} {K G T W : L → Operator I}
variable {J K₀ T₀ G₀ : Bool → Operator I}

def shared (R X Y : Operator I) := (dot R (X*Y)+dot R (Y*X))/2

theorem quadratic (s : source J R) (u : bounded X) (v : bounded Y) (t : ℝ) :
    (t * result J X + result J Y)^2 ≤ t^2 + 2*shared R X Y*t + 1 := by
  have h : (t • X+Y).IsHermitian := by
    simp only [IsHermitian,conjTranspose_add,conjTranspose_smul,star_trivial,
      (bounded_herm u).eq,(bounded_herm v).eq]
  have q := binary_variance s h
  simp only [result,add_score,scale_score,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,smul_add] at q
  have x := dot_mono s.total (bounded_square u)
  have y := dot_mono s.total (bounded_square v)
  rw [dot_max,s.unit] at x y
  unfold result shared
  nlinarith only [q,y,mul_le_mul_of_nonneg_left x (sq_nonneg t)]

theorem quadratic_bound {a b c : ℝ} (h : ∀ t : ℝ, (t*a+b)^2 ≤ t^2+2*c*t+1) :
    0 ≤ 1-c^2 ∧ (b-a*c)^2 ≤ (1-a^2)*(1-c^2) := by
  have d : discrim (1-a^2) (2*(c-a*b)) (1-b^2) ≤ 0 := by
    apply discrim_le_zero
    intro x
    nlinarith only [h x]
  unfold discrim at d
  constructor
  · nlinarith only [h (-c),sq_nonneg (-c*a+b)]
  nlinarith only [d]

end ClockFlow.Recall
