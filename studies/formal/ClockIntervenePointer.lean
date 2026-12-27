import Formal.ClockInterveneComparator

/-! An internal detector with a physical, equal-energy answer bit.
The command rotates only the sensor. In the one-excitation subspace
a real change of basis followed by a controlled copy records the parity.
In the other sectors a Hadamard produces a fair recorded answer. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

abbrev Lab := Pair × Bool

def pm (k : Bool) : ℤ := if k then -1 else 1
def raw (i j : Lab) : ℤ :=
  if i.1.1 = i.1.2 then
    if i.1 = j.1 then pm (i.2 && j.2) else 0
  else if j.1.1 ≠ j.1.2 ∧ j.2 = (i.2 ^^ j.1.1) then pm (i.1.1 && j.1.1) else 0

theorem raw_columns : ∀ i j : Lab, ∑ k, raw i k * raw j k =
    if i = j then 2 else 0 := by decide +kernel

theorem raw_rows : ∀ i j : Lab, ∑ k, raw k i * raw k j =
    if i = j then 2 else 0 := by decide +kernel

theorem raw_sector : ∀ i j : Lab, raw i j ≠ 0 →
    i.1 = j.1 ∨ (i.1.1 ≠ i.1.2 ∧ j.1.1 ≠ j.1.2) := by decide +kernel

theorem raw_read : ∀ p q : Pair, ∀ r : Bool,
    ∑ k, raw (p,false) (k,r) * raw (q,false) (k,r) =
      (if q = p then 1 else 0) + if q.1 ≠ q.2 ∧ p = flip q then pm r else 0 := by
  decide +kernel

/-- Amplitude from i to j. Only the sensor carries a phase. -/
def contact (a : Bool) (i j : Lab) := turn a i.1.1 * scale * ↑(raw i j)

theorem preserves (a : Bool) (i j : Lab) (h : contact a i j ≠ 0) :
    energy i.1 = energy j.1 := by
  have k : raw i j ≠ 0 := by
    intro e
    simp [contact,e] at h
  rcases raw_sector _ _ k with e|⟨x,y⟩
  · rw [e]
  have aux (p : Pair) (n : p.1 ≠ p.2) : energy p = 1 := by
    rcases p with ⟨s,t⟩
    cases s <;> cases t <;> simp [energy,sumLaw,charge] at *
  rw [aux _ x,aux _ y]

theorem turn_norm (a i : Bool) : turn a i * conj (turn a i) = 1 := by
  cases i <;> cases a <;> simp [turn]

theorem contact_product (a : Bool) (i j k : Lab) :
    contact a i k * conj (contact a j k) =
      turn a i.1.1 * conj (turn a j.1.1) / 2 * (↑(raw i k * raw j k) : ℂ) := by
  simp only [contact,map_mul,scale_real,map_intCast,Int.cast_mul]
  linear_combination (turn a i.1.1 * conj (turn a j.1.1) * ↑(raw i k) * ↑(raw j k))*scale_sq

theorem contact_unit (a : Bool) (i j : Lab) :
    (∑ k, contact a i k * conj (contact a j k)) = diagOne i j := by
  simp only [contact_product,← mul_sum,← Int.cast_sum,raw_columns,diagOne]
  by_cases e : i = j
  · subst j
    simp [turn_norm]
  simp [e]

theorem contact_onto (a : Bool) (i j : Lab) :
    (∑ k, contact a k i * conj (contact a k j)) = diagOne i j := by
  calc
    _ = ∑ k, (↑(raw k i * raw k j) : ℂ) / 2 := by
      refine sum_congr rfl fun k _ => ?_
      simp only [contact,map_mul,scale_real,map_intCast,Int.cast_mul]
      rw [mul_mul_mul_comm _ _ _ (↑(raw k j) : ℂ),mul_mul_mul_comm (turn _ _),
        turn_norm,scale_sq]
      ring
    _ = _ := by
      simp only [div_eq_mul_inv,← sum_mul,← Int.cast_sum,raw_rows,diagOne]
      split <;> norm_num

theorem pointer_effect (a r : Bool) (p q : Pair) :
    (∑ k, contact a (p,false) (k,r) * conj (contact a (q,false) (k,r))) =
    turn a p.1 * conj (turn a q.1) * meter r q p := by
  simp only [contact_product,← mul_sum,← Int.cast_sum,raw_read,Int.cast_add,
    meter,diagOne,compareEntry,pm,sgn]
  split_ifs <;> push_cast <;> ring

end ClockNetwork.Intervene.PairTest
