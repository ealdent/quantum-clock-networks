import Formal.ClockCompressedRate

/-!
The compressed reference preserves the exact diluted response on
every input and the grouped energy variance on actual clocks.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Compressed
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Reservoir Flag
variable (a : ℝ) (φ ψ : Source d) {G : Operator X} {δ : ℝ} (P : Pair G δ)
variable (s : SymmetricOp G) (f : weight φ = 1) (l : weight ψ = 1)
variable (m : ℕ) [NeZero m] (Q : Meter m (Window d))
include s f l

theorem local_rule (n : ℕ) [NeZero n] :
    Reservoir.common a φ ψ P (packed n a) (diluted n Q) :=
  (embed n a).reproduce (system_herm φ ψ P a s) (Grouped.local_rule a φ ψ P s f l n Q)

theorem simultaneous (ε : ℝ) (i : 0 < ε) (j : ε ≤ 1) :
    let n := Reservoir.length m ε
    letI : NeZero n := ⟨(length_pos m ε i j).ne'⟩
    Reservoir.common a φ ψ P (packed n a) (diluted n Q) ∧
    Reservoir.error n m ≤ ε ∧
    ε * (packed n a).variance ≤ Grouped.rate a m ∧
    (Fintype.card (Bin n a):ℝ) * ε^9 ≤ 40230 * (10*m:ℝ)^9 := by
  dsimp only
  letI : NeZero (Reservoir.length m ε) := ⟨(length_pos m ε i j).ne'⟩
  exact ⟨local_rule a φ ψ P s f l m Q _,(tolerance m ε i j).1,
    by rw [(embed _ _).same_variance];exact Grouped.spend m a ε i j,
    ninth a m ε i j⟩

end ClockNetwork.Compressed
