import ClockFlow.TagDirect

/-! One neutral register names the test. A single operator on the
system and register contains every binary effect. -/
noncomputable section
namespace ClockFlow.Tag
open Matrix Finset
open Conserving
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
  {M N : Matrix I J ℂ} {A B C X Y U V P F : Operator I}
  {Q G : Operator J} {K : L → Operator I}
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {C₀ : Type*} [Fintype C₀] [DecidableEq C₀] [DecidableEq I]
  {F₀ D : C₀ → Operator I} {p : C₀ → ℝ}

theorem menu_nonneg (h : ∀ c, 0 ≤ F₀ c) : 0 ≤ blockDiagonal F₀ := by
  choose M m using fun c => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h c)
  rw [CStarAlgebra.nonneg_iff_eq_star_mul_self]
  refine ⟨blockDiagonal M,?_⟩
  change _=(blockDiagonal M)ᴴ * blockDiagonal M
  rw [blockDiagonal_conjTranspose,← blockDiagonal_mul]
  exact congrArg blockDiagonal (funext m)

theorem menu_effect (h : ∀ c, F₀ c ∈ Set.Icc 0 1) : blockDiagonal F₀ ∈ Set.Icc 0 1 := by
  refine ⟨menu_nonneg fun _ => (h _).1,sub_nonneg.mp ?_⟩
  have e : 0 ≤ blockDiagonal (1-F₀) :=
    menu_nonneg fun c => sub_nonneg.mpr (h c).2
  rwa [blockDiagonal_sub,blockDiagonal_one] at e

omit [DecidableEq I] in
theorem menu_commute (h : ∀ c, Commute (F₀ c) (D c)) :
    Commute (blockDiagonal F₀) (blockDiagonal D) := by
  rw [Commute,SemiconjBy,← blockDiagonal_mul,← blockDiagonal_mul]
  exact congrArg blockDiagonal (funext fun c => (h c).eq)

def flag (I : Type*) [DecidableEq I] (c : C₀) :=
  blockDiagonal fun k => if k=c then (1:Operator I) else 0

theorem flag_sharp (I : Type*) [DecidableEq I] [Fintype I] (c : C₀) :
    IsStarProjection (flag I c) := by
  constructor
  · change flag I c * flag I c=_
    rw [flag,← blockDiagonal_mul]
    congr 1
    funext k
    split <;> simp
  change (flag I c)ᴴ=_
  rw [flag,blockDiagonal_conjTranspose]
  congr 1
  funext k
  split <;> simp

theorem readable (F₀ : C₀ → Operator I) (c : C₀) :
    Commute (flag I c) (blockDiagonal F₀) := by
  apply menu_commute
  intro k
  split
  · exact Commute.one_left _
  exact Commute.zero_left _

end ClockFlow.Tag
