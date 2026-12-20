import Formal.ClockPairSpanCount

/-!
Each denominator D allows at most D times the span unmarked gaps, plus one exception per interior clock level.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PairSpan
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

open GridRadius (Best Hidden Fits Ends Feasible)
open CompactGrid (Supports Least)
open TwoRead (Weak)
variable {v : Fin d → ℤ} {R D : ℕ}

variable {P Q : Fin d × Fin d} {x₀ x₁ x₂ x₃ : Fin d}


theorem count (p : 2 < d) (s : Supports d 2 η D) :
    d.choose 2 ≤ D*(d-1)+(d-2) := by
  obtain ⟨g,A,B,h,a,_,t⟩ := s
  have w := (TwoRead.three p h).mp t
  have b := Nat.add_le_add (unmarked w h.first g a (SumCapacity.bound h)) (marked w)
  rw [add_comm,filter_card_add_filter_neg_card_eq_card] at b
  exact (many d).trans b

theorem denominator (p : 2 < d) (s : Supports d 2 η D) : d/2 ≤ D := by
  have b := count p s
  rw [Nat.choose_two_right] at b
  by_contra! u
  have v : 2*D+2 ≤ d := by omega
  have k := Nat.mul_le_mul_right (d-1) v
  have j : d - 1 = d-2+1 := by omega
  have x : 2*(D*(d-1)+(d-2))+2 ≤ d*(d-1) := by nlinarith
  omega

theorem four (s : Supports 8 2 η D) : 4 ≤ D := denominator (by decide) s

end ClockNetwork.PairSpan
