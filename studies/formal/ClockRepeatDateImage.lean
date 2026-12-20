import Formal.ClockRepeatDateCertificate

/-!
Identify the two equal ports. Only twelve image lists of the multiset with multiplicities 2, 1, 1 remain.
-/
noncomputable section
open Finset

namespace ClockNetwork.RepeatDate
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open PortAverage (input)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y] {U : Mat X} {x : X → ℂ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)}
variable {f g : ℕ → X → ℂ} {d t n i j k l s : ℕ}

def mark (i : Port) : Port := if i.val=1 then 0 else i

omit [Fintype X] in
theorem duplicate (h : F 0 = F 1) (i : Port) : F i = F (mark i) := by
  unfold mark
  split
  next e =>
    rw [show i=1 from Fin.val_inj.mp e,h]
  rfl

theorem reduced : ∀ i j : Port, edge i j = edge (mark i) (mark j) := by
  decide

set_option synthInstance.maxSize 16384 in
theorem lists : ∀ a b c d : Fin 4,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (mark a=0 ∧ mark b=0 ∧ mark c=2 ∧ mark d=3) ∨
    (mark a=0 ∧ mark b=0 ∧ mark c=3 ∧ mark d=2) ∨
    (mark a=0 ∧ mark b=2 ∧ mark c=0 ∧ mark d=3) ∨
    (mark a=0 ∧ mark b=2 ∧ mark c=3 ∧ mark d=0) ∨
    (mark a=0 ∧ mark b=3 ∧ mark c=0 ∧ mark d=2) ∨
    (mark a=0 ∧ mark b=3 ∧ mark c=2 ∧ mark d=0) ∨
    (mark a=2 ∧ mark b=0 ∧ mark c=0 ∧ mark d=3) ∨
    (mark a=2 ∧ mark b=0 ∧ mark c=3 ∧ mark d=0) ∨
    (mark a=2 ∧ mark b=3 ∧ mark c=0 ∧ mark d=0) ∨
    (mark a=3 ∧ mark b=0 ∧ mark c=0 ∧ mark d=2) ∨
    (mark a=3 ∧ mark b=0 ∧ mark c=2 ∧ mark d=0) ∨
    (mark a=3 ∧ mark b=2 ∧ mark c=0 ∧ mark d=0) := by
  decide

theorem difference (z : ℂ) : 2*Complex.I*(z.im:ℂ) = z - conj z := by
  apply Complex.ext <;> simp
  ring

end ClockNetwork.RepeatDate
