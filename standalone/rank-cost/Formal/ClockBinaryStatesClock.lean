import Formal.ClockBinaryStatesPair

/-!
Specialize the two-state discrimination problem to the same
eighteen physical transitions. The ninth power applies to the
unconditional probability of a wrong answer.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinaryStates
open Readout Resonance Register Offset Apparatus Grouped

open Challenge Storage
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {H P : Operator X} {n : ℕ}
variable (L : Fin n → Link H P)

theorem even_power {k : ℕ} (d : n = 2*k) (r : Rate L (fun x => (Real.sqrt x)^n)) :
    Rate L (fun x => x^k) := by
  have t (x : ℝ) (p : 0 < x) : (Real.sqrt x)^n = x^k := by
    rw [d,pow_mul,Real.sq_sqrt p.le]
  refine ⟨fun w u => ?_,?_⟩
  · obtain ⟨c,v,h⟩ := r.1 w u
    refine ⟨c,v,fun I i A => ?_⟩
    obtain ⟨p,z⟩ := h I A
    exact ⟨p,by simpa only [t _ p] using z⟩
  obtain ⟨C,v,h⟩ := r.2
  refine ⟨C,v,fun ε p b => ?_⟩
  obtain ⟨A,h,e,u⟩ := h ε p b
  exact ⟨A,by simpa only [t _ p] using h,e,u⟩

variable {d : ℕ} [NeZero d] (φ ψ : Source d) {G : Operator X} {δ : ℝ}
variable (Q : Pair G δ) (a : ℝ) (s : SymmetricOp G) (f : weight φ = 1) (l : weight ψ = 1)
variable (hd : 2 ≤ d) (j : a ≠ 0)
include s f l hd j

theorem clock :
    ∃ L : Fin 18 → Link (Apparatus.system φ ψ Q a) (lamp d (Bank d X)),
      (∀ i, (L i).gap = a * gaps i) ∧
      Fintype.card (Ticket 18) = 72 ∧ Exam L ∧ Rate L (fun x => x^9) := by
  obtain ⟨L,v,g,h⟩ := RankCost.complete φ ψ Q a s f l hd j
  have y := system_herm φ ψ Q a s
  exact ⟨L,v,Challenge.number,exam L y sharp (by decide) g,
    even_power L rfl (rate L y sharp (by decide) g h)⟩

end ClockNetwork.BinaryStates
