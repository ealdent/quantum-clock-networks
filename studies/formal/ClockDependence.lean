import Formal.ClockPointerStats

/-!
A static table need not certify independent settings. Bound the
advantage possible when a shared classical source has a different
distribution for each choice. No restriction on the number of
classical labels beyond finiteness.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Bell

variable {X : Type} [Fintype X]

variable {Y : Type} [Fintype Y]

def discrepancy (p : Bool → Bool → Y → ℝ) (q : Y → ℝ) :=
  (∑ i, ∑ j, ∑ y, |p i j y - q y|) / 8

structure Conditional (Y : Type) [Fintype Y] (w : Joint X) where
  mass : Bool → Bool → Y → ℝ
  nn : ∀ i j l, 0 ≤ mass i j l
  total : ∀ i j, ∑ l, mass i j l = 1
  first : Bool → Y → ℝ
  second : Bool → Y → ℝ
  left_bound : ∀ i l, |first i l| ≤ 1
  right_bound : ∀ j l, |second j l| ≤ 1
  agrees : ∀ i j, corr w i j = ∑ l, mass i j l * (first i l * second j l)

variable {w : Joint X} (a : Conditional Y w) (q : Y → ℝ)
def common (i j : Bool) := ∑ l, q l * (a.first i l * a.second j l)

theorem baseline (h : ∀ l, 0 ≤ q l) (k : ∑ l, q l = 1) :
    |chsh (common a q false false) (common a q false true)
      (common a q true false) (common a q true true)| ≤ 2 := by
  simp only [chsh,common,← sum_add_distrib,← sum_sub_distrib,← mul_add,← mul_sub]
  refine (abs_sum_le_sum_abs ..).trans ?_
  conv_rhs => rw [← one_mul (2:ℝ),← k,sum_mul]
  refine sum_le_sum fun l _ => ?_
  rw [abs_mul,abs_of_nonneg (h _),mul_add]
  exact mul_le_mul_of_nonneg_left (EdgeBell.classical _ _ _ _
    (a.left_bound false l) (a.left_bound true l) (a.right_bound false l)
    (a.right_bound true l)) (h l)

theorem change (i j : Bool) :
    |corr w i j - common a q i j| ≤ ∑ l, |a.mass i j l - q l| := by
  rw [a.agrees,common,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun l _ => ?_)
  rw [← sub_mul,abs_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (mul_le_one₀ (a.left_bound ..) (abs_nonneg _) (a.right_bound ..))

theorem dependence (h : ∀ l, 0 ≤ q l) (k : ∑ l, q l = 1) :
    |statistic w| ≤ 2 + 8 * discrepancy a.mass q := by
  let z := chsh (common a q false false) (common a q false true)
    (common a q true false) (common a q true true)
  have p : |z| ≤ 2 := baseline a q h k
  let d (i j) := corr w i j - common a q i j
  have u : statistic w = z + (d false false + d false true + d true false - d true true) := by
    unfold statistic z chsh d; ring
  rw [u]
  refine (abs_add_le ..).trans (add_le_add p ?_)
  refine (abs_sub ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add (abs_add_le ..) le_rfl)) le_rfl |>.trans ?_)
  simp only [discrepancy,Fintype.sum_bool,d]
  linarith only [change a q false false,change a q false true,change a q true false,
    change a q true true]

end ClockNetwork.Notebook
