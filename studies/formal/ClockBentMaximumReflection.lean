import Formal.ClockBandMaximumPeriod

/-!
Reflect indices about the axis of an integer quadratic modulo 2m. When m is at least three, at least one of zero and one moves to a different residue modulo m.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BentMaximum
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open BandClock (Site node atom band localClock)
open ToneRead (spin)
open ExchangeRead (angle shifted contrast)
open ExchangeLimit (Grid Separated)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] {d r m n : ℕ} {s t : ℝ}
variable {i j : Fin d} {x y : Site d} {F H : Site d → ℝ}
open QuadraticLadder (Freq)
variable {D : ℕ}
open BandMaximum (Cross rate guarantee)
open QuadraticLadder (left bow)
variable {L : ℕ}


theorem residue (p : 3 ≤ m) (q : 1 ≤ L) :
    ∃ i, i ≤ 1 ∧ i%m ≠ (L-i)%(2*m)%m := by
  have g (n : ℕ) : n%(2*m)%m = n%m :=
    Nat.mod_mod_of_dvd n (dvd_mul_left _ _)
  by_cases e : L%m = 0
  · refine ⟨1,le_rfl,?_⟩
    rw [g,Nat.mod_eq_of_lt (by omega : 1 < m)]
    intro h
    have a : L%m = ((L-1)+1)%m := by rw [Nat.sub_add_cancel q]
    rw [e,Nat.add_mod (L-1),← h,Nat.mod_eq_of_lt (by omega : 1 < m),
      Nat.mod_eq_of_lt (by omega : 1+1 < m)] at a
    omega
  exact ⟨0,by decide,by rw [Nat.sub_zero,g,Nat.zero_mod];exact Ne.symm e⟩

theorem pair (p : 3 ≤ m) (q : 1 ≤ L) (b : 2*m ≤ d) :
    ∃ i j : Fin d, i.val%m ≠ j.val%m ∧ ∃ k : ℕ, L = i.val+j.val+2*m*k := by
  obtain ⟨i,u,h⟩ := residue p q
  have y := Nat.mod_lt (L-i) (by omega : 0 < 2*m)
  refine ⟨⟨i,by omega⟩,⟨(L-i)%(2*m),by omega⟩,h,(L-i)/(2*m),?_⟩
  have e := Nat.mod_add_div (L-i) (2*m)
  dsimp
  omega

end ClockNetwork.BentMaximum
