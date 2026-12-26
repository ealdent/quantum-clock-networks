import Formal.ClockStoragePacking

/-!
Integer independence gives distinct translates throughout each
finite box. Bound the probability lost under every such shift.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]

def Independent (x : Y → ℝ) :=
  ∀ z : Y → ℤ, (∑ j, (z j:ℝ) * x j) = 0 → ∀ j, z j = 0

abbrev Box (Y : Type) (n : ℕ) := Y → Fin (n+1)
def move (x : Y → ℝ) (n : ℕ) (k : Box Y n) := ∑ i, (k i).val * x i

variable {x : Y → ℝ}
theorem no_ties (e : Independent x) (n : ℕ) : Function.Injective (move x n) := by
  intro k l a
  have u : ∑ i, (((k i).val:ℤ)-(l i).val:ℤ) * x i = 0 := by
    simp only [Int.cast_sub,Int.cast_natCast,sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr a
  funext i
  have b := e (fun j => ((k j).val:ℤ)-(l j).val) u i
  exact Fin.ext (by omega)

variable {p : Law I} {c : Y → ℝ}
theorem box_error (h : ∀ i, p.closeBy (x i) (c i)) (g : ∀ i, 0 ≤ c i)
    (n : ℕ) (k : Box Y n) :
    p.closeBy (move x n k) ((n:ℝ) * ∑ i, c i) := by
  intro A t
  have a := Law.collect (fun i => (h i).nat (k i).val) A t
  rw [mul_sum]
  refine a.trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (g i))
  exact_mod_cast (Nat.lt_succ_iff.mp (k i).isLt)

theorem points (e : Independent x) (h : ∀ i, p.closeBy (x i) (c i))
    (g : ∀ i, 0 ≤ c i) (n : ℕ) :
    ((n:ℝ)+1)^Fintype.card Y * (1 - (n:ℝ) * ∑ i, c i) ≤ (p.footprint.card:ℝ) := by
  have u (k : Box Y n) :
      1 - (n:ℝ) * ∑ i, c i ≤ p.mass p.footprint (move x n k) := by
    have l := (abs_le.mp (box_error h g n k p.footprint 0)).1
    rw [zero_add,p.all] at l
    linarith only [l]
  simpa only [Box,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    using p.packing _ (no_ties e n) u

end ClockNetwork.Storage
