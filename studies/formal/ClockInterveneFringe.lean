import Formal.ClockInterveneComparator

/-! Reduction of the full four-outcome experiment. Only two complex
off-diagonal entries contribute to the parity. The first sees the sum
of the two angles. The second sees their difference. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

def slot (x : Pair) : Box := (x,flip x)
def signal (ρ : Table Box) (x : Pair) := ρ (slot x) (slot (flip x))
def fringe (ρ : Table Box) := ∑ x, signal ρ x

def count (ρ : Table Box) (a b r s : Bool) :=
  weight (set a b ρ) (detector r s)
def rate (ρ : Table Box) := (weight ρ agreement).re

theorem flip_flip (x : Pair) : flip (flip x) = x := by simp [flip]

theorem product_swap (i j : Box) :
    compareEntry (alice j) (alice i) * compareEntry (bob j) (bob i) =
      if i.2 = flip i.1 ∧ j = slot (flip i.1) then 1 else 0 := by
  have k : ∀ i j : Box,
      ((alice j).1 ≠ (alice j).2 ∧ alice i = flip (alice j)) ∧
      ((bob j).1 ≠ (bob j).2 ∧ bob i = flip (bob j)) ↔
      i.2 = flip i.1 ∧ j = slot (flip i.1) := by decide +kernel
  rw [compareEntry,compareEntry,ite_mul,one_mul,zero_mul,← ite_and]
  simp only [k]

theorem compare_sum (ρ : Table Box) :
    ∑ i, ∑ j, ρ i j * (compareEntry (alice j) (alice i) *
      compareEntry (bob j) (bob i)) = fringe ρ := by
  simp_rw [product_swap]
  rw [Fintype.sum_prod_type]
  simp [fringe,signal,ite_and,slot]

theorem rate_entry (i j : Box) :
    agreement i j = (diagOne i j +
      compareEntry (alice i) (alice j) * compareEntry (bob i) (bob j))/2 := by
  simp only [agreement,Pi.add_apply,detector,meter,sgn,if_true,Bool.false_eq_true,if_false]
  rw [← both_diag]
  ring

theorem diag_sum (ρ : Table Box) : ∑ i, ∑ j, ρ i j * diagOne j i = total ρ := by
  simp [diagOne,total]

theorem rate_formula {ρ : Table Box} (h : State ρ) :
    rate ρ = (1 + (fringe ρ).re)/2 := by
  have t : weight ρ agreement = (total ρ + fringe ρ)/2 := by
    rw [← compare_sum,← diag_sum]
    simp only [weight,rate_entry,div_eq_mul_inv,← mul_assoc,mul_add,sum_add_distrib,← sum_mul]
  rw [rate,t,h.one,div_ofNat_re,add_re,one_re]

/-- A single sensor flip has zero coefficient. This is only used
to recover each individual outcome, never to bound the joint parity. -/
def Balanced (ρ : Table Box) := ∀ i j, ρ i j ≠ 0 →
    (i.1.1 = j.1.1 ↔ i.1.2 = j.1.2)

theorem no_single (ρ : Table Box) (h : Balanced ρ) (r s : Bool) (i j : Box) :
    ρ i j * detector r s j i = ρ i j * (diagOne j i + sgn r * sgn s *
      (compareEntry (alice j) (alice i) * compareEntry (bob j) (bob i)))/4 := by
  by_cases e : ρ i j = 0
  · rw [e,zero_mul,zero_mul,zero_div]
  have m := h i j e
  have a : diagOne (alice j) (alice i) * compareEntry (bob j) (bob i) = 0 := by
    simp only [diagOne,compareEntry,alice,bob,flip,Prod.mk.injEq]
    split_ifs <;> simp
    grind
  have b : compareEntry (alice j) (alice i) * diagOne (bob j) (bob i) = 0 := by
    simp only [diagOne,compareEntry,alice,bob,flip,Prod.mk.injEq]
    split_ifs <;> simp
    grind
  rw [detector,meter,meter,← both_diag]
  linear_combination (ρ i j * sgn s/4)*a + (ρ i j * sgn r/4)*b

theorem count_formula {ρ : Table Box} (n : State ρ) (h : Balanced ρ) (a b r s : Bool) :
    count ρ a b r s = (1 + sgn r * sgn s * fringe (set a b ρ))/4 := by
  let u := set a b ρ
  have d : Balanced u := by
    intro i j k
    exact h i j (right_ne_zero_of_mul k)
  change (∑ i, ∑ j, u i j * detector r s j i) = (1 + sgn r * sgn s * fringe u)/4
  rw [← (show total u = 1 from (set_state n a b).one),← diag_sum,← compare_sum]
  simp only [no_single u d,mul_add,sum_add_distrib,div_eq_mul_inv,← sum_mul]
  congr 2
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end ClockNetwork.Intervene.PairTest
