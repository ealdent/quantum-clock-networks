import Formal.ClockCyclicReadChoose

/-!
Changing positive mixture weights does not change the available perfect readers. A zero Born probability forces every occupied mode to give zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CyclicRead
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I]
variable {ρ σ : Mat Z} {F H : Z → ℝ} {m n d r : ℕ} {s t : ℝ} {i j : Z}
open BinarySign (mat op)
open ExchangeRead (shifted angle)
variable {A B : Mat Z} {T : Operator Z} {k l : Fin m}
open BandClock (Site band node atom localClock)
variable {P δ : ℝ} {x y : Site d} {w : Fin r → ℝ}
variable {u : Fin r → ℝ} {z : I → Site d → ℂ}
variable {R : Operator (Site d)} {B : I → Operator (Site d)}


theorem transfer_zero (p : 0 < d) (a : ∀ i, 0 < u i) (w : Fin r → ℝ)
    (v : Site d → ℂ) (g : Effect R) (e : probability R (rotate v (source d u)) = 0) :
    probability R (rotate v (source d w)) = 0 := by
  have f (y : Fin r → ℝ) : probability R (rotate v (source d y)) =
      ∑ i, y i / (d:ℝ) * mean R (v*atom d i.val) :=
    EnergyShell.integrate R v (fun k : Fin r => atom d k.val) (fun k => y k / d)
  rw [f] at e ⊢
  have k := (sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (div_nonneg (a i).le (Nat.cast_nonneg d)) (g.lower _))).mp e
  exact sum_eq_zero fun i h => by
    rw [(mul_eq_zero.mp (k i h)).resolve_left (div_pos (a i) (Nat.cast_pos.mpr p)).ne',
      mul_zero]

theorem transfer_one (p : 0 < d) (q : r ≤ d) (f : Law u) (a : ∀ i, 0 < u i)
    (t : Law w) {v : Site d → ℂ} (b : UnitPhases v) (g : Effect R)
    (e : probability R (rotate v (source d u)) = 1) :
    probability R (rotate v (source d w)) = 1 := by
  have x := ExchangeRead.rotate_state (state p q f) b
  have y := ExchangeRead.rotate_state (state p q t) b
  have k := transfer_zero p a w v (Abstain.complement g)
    (by rw [Epoch.other x,e,sub_self])
  rw [Epoch.other y] at k
  exact (sub_eq_zero.mp k).symm

theorem transfer (p : 0 < d) (q : r ≤ d) (f : Law u) (a : ∀ i, 0 < u i)
    (t : Law w) (b : ∀ j, UnitPhases (z j))
    (g : TickLimit.Reads B (fun j => rotate (z j) (source d u))) :
    TickLimit.Reads B (fun j => rotate (z j) (source d w)) := by
  refine ⟨g.1,fun i j => ?_⟩
  have k := g.2 i j
  split
  · next h => exact transfer_one p q f a t (b j) (g.1.1 i) (k.trans (if_pos h))
  next h => exact transfer_zero p a w (z j) (g.1.1 i) (k.trans (if_neg h))

end ClockNetwork.CyclicRead
