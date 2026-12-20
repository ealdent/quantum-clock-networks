import Formal.ClockHiddenBitMarginals

/-!
Two costs of reading the same light. An independent sharp reference
has minimax error one half. A correlated marker stores an orthogonal
pair of stationary states with identical local statistics, and a
single invariant joint effect reads them perfectly.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.HiddenBit
open Readout Resonance Register Offset Apparatus Grouped

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]
variable (φ ψ : Source d) {G : Operator X} {δ : ℝ} (Q : Pair G δ)
variable (s : SymmetricOp G) (h : weight φ = 1) (k : weight ψ = 1)

open Stationary Storage
include s h k
variable (a : ℝ) (hd : 2 ≤ d)
include hd

theorem independent {Y : Type} [Fintype Y] (j : a ≠ 0) (r : Reference Y)
    (z : r.variance = 0) (ε : ℝ) :
    reads (Apparatus.system φ ψ Q a) (lamp d (Bank d X)) r ε ↔ 1/2 ≤ ε := by
  obtain ⟨W⟩ := clock φ ψ Q s h k hd
  exact W.exact_half (lift_sym _ (Offset.conserves Q s d).herm)
    (Offset.symmetric _ _ _ _) (yes_effect sharp) j r z ε

theorem joint_bit :
    ∃ U V : Space d (Bank d X) × Fin 28 → ℂ,
      weight U = 1 ∧ weight V = 1 ∧ dot U V = 0 ∧
      Eigen (taggedLaw φ ψ Q a) (Register.total d δ) U ∧
      Eigen (taggedLaw φ ψ Q a) (Register.total d δ) V ∧ LocalEquals U V ∧
      ∃ T, Effect T ∧ Commute (taggedLaw φ ψ Q a) T ∧ mean T U = 1 ∧ mean T V = 0 ∧
        ∀ x, mean T (Stationary.attach φ ψ Q h k x) = mean (lamp d (Bank d X)) x := by
  obtain ⟨W⟩ := clock φ ψ Q s h k hd
  let B := Stationary.bands φ ψ Q h k
  obtain ⟨T,m,c,g⟩ := light φ ψ Q a s h k
  refine ⟨mark B W.u,mark B W.v,(isometry B _).trans W.one,(isometry B _).trans W.two,
    (mixed_form _ (isometry B) _ _).trans (W.orthogonal sharp.herm),
    tag_energy φ ψ Q a s h k W.first,tag_energy φ ψ Q a s h k W.second,
    W.equal.local_eq B (Offset.symmetric _ _ _ _),T,m,c,
    (g _).trans W.on,(g _).trans W.off,g⟩

end ClockNetwork.HiddenBit
