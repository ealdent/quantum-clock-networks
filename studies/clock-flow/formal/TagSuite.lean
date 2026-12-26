import ClockFlow.TagProduct

/-! One binary question for a finite collection of commands. The
reference, system and setting can all be inside a stationary universe. -/
noncomputable section
namespace ClockFlow.Tag
open Matrix Finset
open Conserving
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
  {M N : Matrix I J ℂ} {A B C X Y U V P F : Operator I}
  {Q G : Operator J} {K : L → Operator I}
open scoped MatrixOrder
variable {C₀ : Type*} [Fintype C₀] [DecidableEq C₀] [DecidableEq I]
  {F₀ D : C₀ → Operator I} {p : C₀ → ℝ}
variable [DecidableEq J] {O : C₀ → Type*} [∀ c, Fintype (O c)]
  {S : C₀ → Operator I} {T : C₀ → Operator J}
  {W : (c : C₀) → O c → Operator I}

def question (S : C₀ → Operator I) (T : C₀ → Operator J)
    (W : (c : C₀) → O c → Operator I) :=
  blockDiagonal fun c => direct (S c) (T c) (W c)

def charge (C₀ : Type*) [DecidableEq C₀] (A : Operator I) (G : Operator J) :=
  blockDiagonal fun _ : C₀ => balance A G

theorem combined (s : ∀ c, IsStarProjection (S c)) (t : ∀ c, IsStarProjection (T c))
    (w : ∀ c, complete (W c)) :
    question S T W ∈ Set.Icc 0 1 ∧
    ∀ c, Commute (flag (I × J) c) (question S T W) :=
  ⟨menu_effect fun c => direct_effect (s c) (t c) (w c),readable _⟩

theorem combined_conserves (a : A.IsHermitian) (g : G.IsHermitian)
    (s : ∀ c, Commute A (S c)) (t : ∀ c, Commute G (T c))
    (w : ∀ c l, Commute A (W c l)) :
    Commute (charge C₀ A G) (question S T W) :=
  menu_commute fun c => direct_conserves a g (s c) (t c) (w c)

theorem combined_law (s : ∀ c, IsStarProjection (S c)) (t : ∀ c, IsStarProjection (T c))
    (W : (c : C₀) → O c → Operator I) (M : Matrix I J ℂ) (p : C₀ → ℝ) (c : C₀) :
    (trace (independent (state M) p * (flag (I × J) c * question S T W))).re =
      p c * report (S c) (T c) M (W c) := by
  rw [question,joint_read,direct_born (s c) (t c)]

theorem source (a : A.IsHermitian) (g : G.IsHermitian) (m : A*M=M*G)
    (u : weight M=1) (n : ∀ c, 0 ≤ p c) (r : ∑ c, p c=1) :
    GroundRelation.density (independent (state M) p) ∧
    Commute (charge C₀ A G) (independent (state M) p) ∧
    ∀ c, (trace (independent (state M) p * flag (I × J) c)).re=p c := by
  obtain ⟨x,y⟩ := stationary a g m
  exact ⟨product_density (state_density u) n r,
    product_stationary (show Commute (balance A G) (state M) from x.trans y.symm) _,
    command_weight (state_density u) _⟩

end ClockFlow.Tag
