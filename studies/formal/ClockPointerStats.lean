import Formal.ClockPointerBorn

/-!
Compute the CHSH statistic using only the setting and reply
registers. Count a blank as zero, equivalent in expectation to
an independent fair answer. No division by successful trials.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Bell

variable {X : Type} [Fintype X]

def sign : Reply → ℝ
  | none => 0
  | some true => 1
  | some false => -1

variable (w : Joint X) (i j : Bool)
def raw := ∑ a, ∑ b, sign a * sign b * seen i j a b w
def corr := raw w i j / settings w i j
def statistic := Bell.chsh (corr w false false) (corr w false true)
  (corr w true false) (corr w true true)

variable (M : Experiment X) (p t r s : Ket Bool) (u : Vector X)

theorem unnormalized :
    raw (memory M p t r s u) i j = prob p i * prob t j *
      (prob r true * prob s true * Bell.corr M u i j) := by
  rw [raw,← difference_full]
  simp only [Fintype.sum_option,Fintype.sum_bool,sign,zero_mul,mul_zero,add_zero,zero_add,
    response,full_report]
  ring

theorem recorded_pair (m : weight u = 1) (h : prob p i ≠ 0) (k : prob t j ≠ 0) :
    corr (memory M p t r s u) i j = prob r true * prob s true * Bell.corr M u i j := by
  rw [corr,independent M p t r s u i j m,unnormalized]
  field_simp

def free (p : Ket Bool) := ∀ i, prob p i ≠ 0

theorem free_fair : free fair := fun i => by rw [uniform]; norm_num

theorem all_trials (m : weight u = 1) (h : free p) (k : free t) :
    statistic (memory M p t r s u) = prob r true * prob s true * Bell.score M u := by
  have d (i j) := recorded_pair i j M p t r s u m (h i) (k j)
  simp only [statistic,d,Bell.score,Bell.chsh,mul_add,mul_sub]

structure Account (Y : Type) [Fintype Y] (w : Joint X) where
  mass : Y → ℝ
  nn : ∀ l, 0 ≤ mass l
  total : ∑ l, mass l = 1
  first : Bool → Y → ℝ
  second : Bool → Y → ℝ
  left_bound : ∀ i l, |first i l| ≤ 1
  right_bound : ∀ j l, |second j l| ≤ 1
  agrees : ∀ i j, corr w i j = ∑ l, mass l * (first i l * second j l)

theorem local_bound {Y : Type} [Fintype Y] (a : Account Y w) : |statistic w| ≤ 2 := by
  simp only [statistic,Bell.chsh,a.agrees,← sum_add_distrib,← sum_sub_distrib,← mul_add,← mul_sub]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have k := a.total
  conv_rhs => rw [← one_mul (2:ℝ),← k,sum_mul]
  refine sum_le_sum fun l _ => ?_
  rw [abs_mul,abs_of_nonneg (a.nn _),mul_add]
  exact mul_le_mul_of_nonneg_left (EdgeBell.classical _ _ _ _
    (a.left_bound false l) (a.left_bound true l) (a.right_bound false l)
    (a.right_bound true l)) (a.nn l)

end ClockNetwork.Notebook
