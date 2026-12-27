import Formal.ClockApparatusPrecision

/-!
Apply the precision bound to an observer on the
six-tick clock built from ten six-site four-color rings.
Every normalized choice of private terms is allowed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y]

open Offset Flag
local instance : Fact (2 < 6) := ⟨by decide⟩
set_option synthInstance.maxSize 1024

variable (r : Reference Y) (φ ψ : Source 6)
variable (h : weight φ = 1) (k : weight ψ = 1)
include h k
theorem six_guess (Q : Meter 6 (Window 6)) (t : permitted r 1 φ ψ sixBanks Q)
    (y : ZMod 6) (e : Flag.optimum 6 1 1 - 0.0001 ≤
      Flag.guess Q 1 (left sixBanks 6) (right sixBanks 6) y 1) :
    8.82796 ≤ Real.sqrt r.variance := by
  obtain ⟨p⟩ := top_exists
  exact guess_precision r p (guess_cost r p 1 φ ψ sixBanks ring_sym h k Q t 1
    one_ne_zero zero_le_one le_rfl y e)

theorem six_event {m : ℕ} [NeZero m] (Q : Meter m (Window 6)) (t : permitted r 1 φ ψ sixBanks Q)
    (l : ZMod m) (x z y : ZMod 6) (n : x ≠ z)
    (e : Real.sqrt 3/5 - 0.0001 ≤ |impact (left sixBanks 6) (right sixBanks 6) 1 x z y 1 Q l|) :
    27.58707 ≤ Real.sqrt r.variance := by
  obtain ⟨p⟩ := top_exists
  apply event_precision r p
  apply event_cost r p 1 φ ψ sixBanks ring_sym h k 1 one_ne_zero zero_le_one le_rfl Q t l x z y n
  norm_num [Flag.factor] at e ⊢
  exact e

end ClockNetwork.Apparatus
