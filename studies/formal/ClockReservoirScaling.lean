import Formal.ClockReservoirOrder

/-!
At positive bias and visibility the two original
games both need and suffice with energy variance
proportional to inverse shortfall at fixed system size.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Flag
variable (a : ℝ) (φ ψ : Source d) {G : Operator X} {δ : ℝ} (P : Pair G δ)
variable (s : SymmetricOp G)
variable (η : ℝ) (x z y : ZMod d) {b : ℝ} (h : 0 < b) (k : b ≤ 1)
variable (u : 0 < η) (v : η ≤ 1)
variable (f : weight φ = 1) (l : weight ψ = 1) (g : a ≠ 0)
include h u g in
theorem positive_charge (d2 : 2 ≤ d) : 0 < charge a η d b := by
  have t : 0 < (d:ℝ)-1 := sub_pos.mpr (by exact_mod_cast d2)
  have j := mean_pos (d:=d) η
  have o := Flag.length_pos d η
  rw [charge,tilt]
  positivity

include s h k u v f l g
theorem guess_order (d2 : 2 ≤ d) :
    inverse_order (fun ε => guessCost a φ ψ P η y ε b) := by
  obtain ⟨p⟩ := top_exists
  exact order_of_bounds _ (positive_charge a η h u g d2) (sq_nonneg (a*p.level/2))
    (fun ε i j => guess_bounds a φ ψ P s η y h.le k u.le v ε i j p f l g)

theorem event_order (ne : x ≠ z) :
    inverse_order (fun ε => eventCost a φ ψ P η x z y ε b) := by
  obtain ⟨p⟩ := top_exists
  exact order_of_bounds _ (eventCharge_pos a η u.ne' h g) (sq_nonneg (a*p.level/2))
    (fun ε i j => event_bounds a φ ψ P s η x z y h.le k u.le v ε i j p f l g ne)

end ClockNetwork.Reservoir
