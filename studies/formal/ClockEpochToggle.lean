import Formal.ClockExchangeReadLottery

/-!
Choose a finite distribution on a single real time.
For each listed nonzero frequency include an independent
coin deciding whether to add its half-period. A paired
ticket cancels the corresponding phase exactly.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Epoch
open Readout Resonance Register Offset Apparatus Grouped

open ExchangeRead EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

abbrev Coins (J : Type) := J → Bool
def changeAt (i : J) (b : Coins J) : Coins J := fun j => if i=j then !(b j) else b j

omit [Fintype J] in
theorem twice (i : J) : Function.Involutive (changeAt i) := by
  intro b;funext j
  by_cases h : i=j <;> simp [changeAt,h]

def piece (G : J → ℝ) (b : Coins J) (i : J) := if b i then π / G i else 0
def time (G : J → ℝ) (b : Coins J) := ∑ i, piece G b i
variable {G : J → ℝ} {a : J}

theorem diff (G : J → ℝ) (a : J) (b : Coins J) :
    time G (changeAt a b) - time G b =
      if b a then -(π/G a) else π/G a := by
  rw [time,time,← sum_sub_distrib,sum_eq_single_of_mem a (mem_univ _)]
  · cases h : b a <;> simp [piece,changeAt,h]
  intro i _ e
  simp [piece,changeAt,Ne.symm e]

theorem half_turn (u : G a ≠ 0) (b : Coins J) :
    ToneRead.spin (G a * time G (changeAt a b)) =
      -ToneRead.spin (G a * time G b) := by
  have p : G a * time G (changeAt a b) =
      (if b a then -π else π) + G a * time G b := by
    rw [← sub_eq_iff_eq_add,← mul_sub,diff]
    split_ifs <;> field_simp
  have q : ToneRead.spin (if b a then -π else π) = -1 := by
    apply Complex.ext <;> split_ifs <;>
      simp [(ToneRead.components _).1,(ToneRead.components _).2]
  rw [p,ToneRead.add,q,neg_one_mul]

theorem cancel_time (u : G a ≠ 0) :
    ∑ b, ToneRead.spin (G a * time G b) = 0 := by
  let e := (twice a).toPerm
  have h := Equiv.sum_comp e fun b => ToneRead.spin (G a * time G b)
  change ∑ b, ToneRead.spin (G a * time G (changeAt a b)) = _ at h
  simp only [half_turn u,sum_neg_distrib] at h
  linear_combination -h/2

end ClockNetwork.Epoch
