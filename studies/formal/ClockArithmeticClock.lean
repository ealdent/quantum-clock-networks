import Formal.ClockArithmeticIndependent

/-!
The least reference dimension for an all-input reading of the
completion light grows as the inverse ninth power of the error.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

open Readout Resonance Register Offset Apparatus
variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]
variable (φ ψ : Source d) {G : Operator X} {δ : ℝ} (P : Pair G δ) (a : ℝ)
variable (s : SymmetricOp G) (f : weight φ = 1) (l : weight ψ = 1)
variable (hd : 2 ≤ d) (j : a ≠ 0)
include s f l hd j

theorem ninth :
    Storage.order (Apparatus.system φ ψ P a) (Storage.lamp d (Bank d X)) 9 :=
  Storage.if_independent φ ψ P a s f l hd j independent

theorem all_accuracies :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
    (Storage.sizesOf φ ψ P a ε).Nonempty ∧
    ∀ n : ℕ, IsLeast (Storage.sizesOf φ ψ P a ε) n →
      c / ε^9 ≤ n ∧ (n:ℝ) ≤ C / ε^9 := by
  obtain ⟨c,C,h,k,b⟩ := ninth φ ψ P a s f l hd j
  refine ⟨c,C,h,k,?_⟩
  intro ε i g
  obtain ⟨m,u,w⟩ := b ε i g
  refine ⟨⟨_,m⟩,?_⟩
  intro n e
  have t : n = Storage.least (Apparatus.system φ ψ P a) (Storage.lamp d (Bank d X)) ε :=
    le_antisymm (e.2 m) (Nat.sInf_le e.1)
  rw [t,div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  exact ⟨u,w⟩

end ClockNetwork.Arithmetic
