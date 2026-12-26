import Formal.ClockChallengeDraw

/-!
For each physical clock with at least two ticks and nonzero coupling,
one fixed list of at most 72 inputs has inverse ninth-power cost.
The prior and correct answers come from the projector alone once
the transition pairs have been chosen.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {n k : ℕ}

theorem scaled_gaps (L : Fin 18 → Link H P) {a : ℝ} (j : a ≠ 0)
    (h : ∀ i, (L i).gap = a * gaps i) : Storage.independent L := by
  intro y k
  apply Arithmetic.independent y
  apply (mul_eq_zero.mp (show a*(∑ i, (y i:ℝ)*gaps i) = 0 from ?_)).resolve_left j
  rw [mul_sum,← k]
  exact sum_congr rfl fun i _ => by dsimp only; rw [h];ring

variable {d : ℕ} [NeZero d] (φ ψ : Source d) {G : Operator X} {δ : ℝ}
variable (Q : Pair G δ) (a : ℝ) (s : SymmetricOp G) (f : weight φ = 1) (l : weight ψ = 1)
variable (hd : 2 ≤ d) (j : a ≠ 0)
include s f l hd j

theorem finite_test :
    ∃ L : Fin 18 → Link (Apparatus.system φ ψ Q a) (lamp d (Bank d X)),
    (∀ i, (L i).gap = a * gaps i) ∧
    (∑ t, draw L t = 1) ∧ (∀ t, 0 < draw L t → weight (vector L t) = 1) ∧
    (∀ t, lamp d (Bank d X) (vector L t) = if t.2.2 then vector L t else 0) ∧
    costLaw L 9 := by
  obtain ⟨L,h⟩ := Storage.links φ ψ Q a s f l hd
  exact ⟨L,h,total L sharp (by decide),legal L,label L sharp,
    game L (system_herm φ ψ Q a s) sharp (scaled_gaps L j h) (by decide) rfl
      (Arithmetic.ninth φ ψ Q a s f l hd j)⟩

end ClockNetwork.Challenge
