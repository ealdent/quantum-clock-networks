import Formal.ClockChallengeSingle

/-!
An existence statement for one fixed finite challenge with a
matching dimension order. The chosen test is independent of the
reader, the input error tolerance and the randomization scheme.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {n k : ℕ}

def costLaw (L : Fin n → Link H P) (k : ℕ) :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    (∀ (I : Type) (_ : Fintype I) (A : Plan H I), c ≤ A.capacity * A.error L ^ k) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
      ∃ A : Plan H Unit, A.accurate P ε ∧ A.error L ≤ ε ∧ A.capacity * ε^k ≤ C)

theorem game (L : Fin n → Link H P) (s : SymmetricOp H)
    (b : Sharp P) (g : Storage.independent L) (u : 0 < n) (e : n = 2*k)
    (w : Storage.order H P k) : costLaw L k := by
  obtain ⟨_,C,_,q,t⟩ := w
  refine ⟨charge L,C,charge_pos L,q,fun _ _ A => A.expected L s b g u e,?_⟩
  intro ε i j
  obtain ⟨a,_,r⟩ := t ε i j
  obtain ⟨A,d,m⟩ := sufficient a
  exact ⟨A,m,A.test_le L u b m,by rw [d];exact r⟩

theorem impossible (L : Fin n → Link H P) (h : costLaw L k) (u : k ≠ 0)
    (A : Plan H I) : A.error L ≠ 0 := by
  obtain ⟨c,_,p,_,f,_⟩ := h
  intro e
  have x := f _ _ A
  rw [e,zero_pow u,mul_zero] at x
  exact p.not_ge x

end ClockNetwork.Challenge
