import ClockFlow.PatternReveal

/-! Every intersection-closed family containing the empty and full
sets occurs, even with binary choices and records, positive probabilities
and an arbitrarily small departure from the uniform product law. -/
noncomputable section
namespace ClockFlow.Schedule
open Matrix Finset Conserving Tag Order Cube
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J D : Type*} [Fintype J] [DecidableEq J]
  {A B U : Finset J} {i : J} {C : Finset J → Prop}
  {x y : Bits J} {a : ℝ}

def balanced (w : Bits J → Bits J → ℝ) :=
  (∀ x y, 0<w x y) ∧ (∀ x, ∑ y, w x y=1) ∧ ∀ y, ∑ x, w x y=1

theorem small (m : ℕ) {e : ℝ} (h : 0<e) : ∃ a : ℝ, 0<a ∧ a*m<1 ∧ a*m<e := by
  let a := min 1 e / (m+1:ℝ)
  have p : 0<a := by unfold a; positivity
  have q : a * (m+1:ℝ)=min 1 e := div_mul_cancel₀ _ (by positivity)
  exact ⟨a,p,by linarith [min_le_left (1:ℝ) e],by linarith [min_le_right (1:ℝ) e]⟩

theorem realization (c : Family C) {e : ℝ} (h : 0<e) :
    ∃ w : Bits J → Bits J → ℝ, balanced w ∧ (∀ x y, |size J * w x y-1|<e) ∧
      ∀ A, autonomous false false w A ↔ C A := by
  obtain ⟨a,k,u,t⟩ := small (rules C).card h
  exact ⟨law (rules C) a,⟨law_pos k u,law_row (proper_rules c) _,law_column _ _⟩,
    law_close k t,fun A => (law_exact k A).trans (rule_test c A)⟩

theorem classification : Family C ↔
    ∃ w : Bits J → Bits J → ℝ, balanced w ∧ autonomous false false w=C := by
  constructor
  · intro c
    obtain ⟨w,b,_,t⟩ := realization c (show (0:ℝ)<1 from zero_lt_one)
    exact ⟨w,b,funext fun A => propext (t A)⟩
  rintro ⟨w,b,rfl⟩
  exact family _ _ fun x y => (b.2.1 x).trans (b.2.1 y).symm

end ClockFlow.Schedule
