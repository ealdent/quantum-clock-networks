import Formal.ClockBatchRestriction

/-!
Restrict tuple amplitudes to tuples using only labels
from S. A finite common phase average realizes this
cut: each label outside S gets the same variable phase.
The exponent counts positions outside S.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Batch
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

def alphabet (x : I → Z) := univ.image x
def cut (S : Finset Z) (u : (I → Z) → ℂ) (x : I → Z) :=
  if alphabet x ⊆ S then u x else 0
def flag (S : Finset Z) (i : Z) : ℝ := if i ∈ S then 0 else 1
def count (S : Finset Z) (x : I → Z) := ∑ k, flag S (x k)
def counter (S : Finset Z) (x : Option (I → Z)) : ℝ :=
  match x with
  | none => 0
  | some y => count S y

omit [Fintype Z] in
theorem inside {x : I → Z} : alphabet x ⊆ S ↔ ∀ k, x k ∈ S := by
  simp [alphabet,image_subset_iff]

omit [Fintype Z] in
theorem size (x : I → Z) : (alphabet x).card ≤ Fintype.card I :=
  card_image_le.trans_eq card_univ

omit [Fintype Z] in
theorem counted (S : Finset Z) (x : I → Z) :
    count S x = 0 ↔ alphabet x ⊆ S := by
  rw [count,inside,sum_eq_zero_iff_of_nonneg (fun i _ =>
    (show 0 ≤ flag S (x i) by unfold flag;split <;> norm_num))]
  simp [flag]

omit [Fintype Z] in
theorem spin_sum (v : I → ℝ) : ToneRead.spin (∑ i, v i) = ∏ i, ToneRead.spin (v i) := by
  have h (s : Finset I) : ToneRead.spin (∑ i ∈ s, v i) = ∏ i ∈ s, ToneRead.spin (v i) := by
    induction s using Finset.induction_on with
    | empty => simp [ToneRead.spin,rotation]
    | @insert a s k ih => rw [sum_insert k,prod_insert k,ToneRead.add,ih]
  exact h univ

omit [Fintype Z] in
theorem count_phase (S : Finset Z) (x : I → Z) (t : ℝ) :
    ∏ k, ExchangeRead.phase (flag S) t (x k) = ToneRead.spin (count S x * t) := by
  simp only [ExchangeRead.phase,count,sum_mul,spin_sum]

omit [Fintype Z] in
theorem cut_sum {u : J → ℝ} (h : Epoch.Removes (counter (I:=I) S) u) (x : I → Z) :
    ∑ k, ToneRead.spin (count S x * u k) =
      if alphabet x ⊆ S then (Fintype.card J:ℂ) else 0 := by
  split
  next p => simp [(counted S x).mpr p,ToneRead.spin,rotation]
  next p =>
    have b : counter S (some x) ≠ counter (I:=I) S none :=
      mt (counted S x).mp p
    have r := h _ _ b
    simp only [ExchangeRead.multiplier,ExchangeRead.phase,counter,zero_mul,
      show ToneRead.spin 0 = 1 by simp [ToneRead.spin,rotation],map_one,mul_one] at r
    exact r

end ClockNetwork.Batch
