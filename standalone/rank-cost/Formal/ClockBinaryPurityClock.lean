import Formal.ClockBinaryPurityChosen

/-!
A one-tick displacement of the initial pointer gives the
other mode at the very same free energy. Use the two selected
links for the first and fourth entries of the clock list.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinaryPurity
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Challenge Storage Selection Spectrum
variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]
variable (φ ψ : Source d) {G : Operator X} {δ : ℝ}
variable (Q : Pair G δ) (a : ℝ) (s : SymmetricOp G) (f : weight φ = 1) (l : weight ψ = 1)
variable (hd : 2 ≤ d) (j : a ≠ 0)

include s f l hd
theorem chosen_links :
    ∃ L : Fin 18 → Link (Apparatus.system φ ψ Q a) (lamp d (Bank d X)),
      (∀ i, (L i).gap = a * gaps i) ∧ apart (L 0) (L 3) := by
  letI : Fact (1 < d) := ⟨hd⟩
  let A := left Q d
  let B := right Q d
  have p : dot (initialState A B) (signal A B 0 1) = 0 := by
    simpa only [add_zero,initialState] using orth_pointer A B 1 0 0 one_ne_zero
  obtain ⟨U,V,c,k,m⟩ := two A B φ ψ (conserves Q s d) f l a _
    (signal_energy Q 0 1) (signal_unit ..) p
  obtain ⟨L,g⟩ := Storage.links φ ψ Q a s f l hd
  refine ⟨fun i => if i=0 then U else if i=3 then V else L i,?_,by simpa using m⟩
  intro i
  dsimp only
  split
  next r => rw [r]; exact c
  split
  next r => rw [r]; exact k
  exact g i

include j
theorem clock :
    ∃ L : Fin 18 → Link (Apparatus.system φ ψ Q a) (lamp d (Bank d X)),
      (∀ i, (L i).gap = a * gaps i) ∧ Fintype.card (Ticket 18) = 72 ∧
      Exam L ∧ (∀ b, purity (pooled L b) < 1) ∧ BinaryStates.Rate L (fun x => x^9) := by
  obtain ⟨L,v,m⟩ := chosen_links φ ψ Q a s f l hd
  have g := Challenge.scaled_gaps L j v
  have r := RankCost.eighteen φ ψ Q a s f l hd j
  have y := system_herm φ ψ Q a s
  exact ⟨L,v,Challenge.number,exam L y sharp (by decide) g,
    both L y sharp (by decide) g 0 3 m,
    even_power L rfl (rate L y sharp (by decide) g r)⟩

end ClockNetwork.BinaryPurity
