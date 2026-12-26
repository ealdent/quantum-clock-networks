import Formal.ClockMixedReferenceAccuracy
import Formal.ClockBinaryPurityClock

/-!
The same fixed pair of genuinely mixed clock signals works with
randomized mixed-reference readers at every accuracy. The lower
bound charges only occupied energies, the upper the full dimension.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.MixedReference
open Readout Resonance Register Offset Apparatus Grouped

open Selection Witness BinaryStates
open scoped ComplexOrder MatrixOrder Kronecker
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {H P : Operator X} {K : Operator Y} {E : I → ℝ}
open Challenge Storage
variable {n : ℕ} {ε : ℝ}

open Spectrum BinaryPurity
variable {d : ℕ} [NeZero d] (φ ψ : Source d) {G : Operator X} {δ : ℝ}
variable (Q : Pair G δ) (a : ℝ) (s : SymmetricOp G) (f : weight φ = 1) (l : weight ψ = 1)
variable (hd : 2 ≤ d) (j : a ≠ 0)
include s f l hd j

theorem clock :
    ∃ L : Fin 18 → Link (Apparatus.system φ ψ Q a) (lamp d (Bank d X)),
      (∀ i, (L i).gap = a * gaps i) ∧ Fintype.card (Ticket 18) = 72 ∧
      Exam L ∧ (∀ b, purity (pooled L b) < 1) ∧ Rate L (fun x => x^9) ∧
      Budget (Apparatus.system φ ψ Q a) (lamp d (Bank d X)) (fun x => x^9) := by
  obtain ⟨L,v,g,e,m,r⟩ := BinaryPurity.clock φ ψ Q a s f l hd j
  have t := transfer _ (system_herm φ ψ Q a s) e (φ:=fun x => x^9)
    (fun _ p => pow_nonneg p.le _) r
  exact ⟨L,v,g,e,m,t,budget L e
    (fun _ b _ _ u => pow_le_pow_left₀ (Set.mem_Ici.mp b) u _) t⟩

end ClockNetwork.MixedReference
