import Formal.ClockRankCostUnique

/-!
The clock proof supplied the matching ninth powers without
assuming a bound on how many other gaps are visible. Uniqueness now
identifies the rational dimension of the full visible span.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RankCost
open Readout Resonance Register Offset Apparatus Grouped

open Storage
variable {X : Type} [Fintype X] {H P : Operator X}

variable {d : ℕ} [NeZero d] (φ ψ : Source d) {G : Operator X} {δ : ℝ}
variable (Q : Pair G δ) (a : ℝ)
variable (s : SymmetricOp G) (f : weight φ = 1) (l : weight ψ = 1)
variable (hd : 2 ≤ d) (j : a ≠ 0)
include s f l hd j

theorem eighteen :
    rank (Apparatus.system φ ψ Q a) (lamp d (Bank d X)) = 18 :=
  unique (half (system_herm φ ψ Q a s) Storage.sharp)
    (twice (Arithmetic.ninth φ ψ Q a s f l hd j))

theorem complete :
    ∃ L : Fin 18 → Link (Apparatus.system φ ψ Q a) (lamp d (Bank d X)),
      (∀ i, (L i).gap = a*gaps i) ∧
      Storage.independent L ∧
      Module.finrank ℚ (space (Apparatus.system φ ψ Q a) (lamp d (Bank d X))) = 18 := by
  obtain ⟨L,p⟩ := Storage.links φ ψ Q a s f l hd
  exact ⟨L,p,Challenge.scaled_gaps L j p,eighteen φ ψ Q a s f l hd j⟩

end ClockNetwork.RankCost
