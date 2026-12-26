import Formal.ClockInterveneComplexCost

/-! With error at most d in each observed rate, each Cartesian
coordinate of the sum coherence can move by at most d. Shrinking
both toward zero is achievable with the difference signal fixed. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset

def trim (d x : ℝ) := if 0 ≤ x then max 0 (x-d) else min 0 (x+d)

def shrink (d : ℝ) (z : ℂ) : ℂ := ⟨trim d z.re,trim d z.im⟩

theorem trim_gap (x : ℝ) {d : ℝ} (h : 0 ≤ d) : |x - trim d x| ≤ d := by
  unfold trim
  rw [abs_le]
  split <;> simp only [max_def,min_def] <;> split <;> constructor <;> linarith

theorem smallest {x y d : ℝ} (h : |x-y| ≤ d) : |trim d x| ≤ |y| := by
  have m := le_abs_self y
  have n := neg_le_abs y
  rw [abs_le] at h ⊢
  unfold trim
  split <;> simp only [max_def,min_def] <;> split <;> constructor <;> linarith

theorem norm_smallest {z u : ℂ} {d : ℝ} (a : |z.re-u.re| ≤ d)
    (b : |z.im-u.im| ≤ d) : ‖shrink d z‖ ≤ ‖u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← normSq_eq_norm_sq,← normSq_eq_norm_sq,normSq_apply,normSq_apply]
  have x := sq_le_sq.mpr (smallest a)
  have y := sq_le_sq.mpr (smallest b)
  simp only [shrink]
  nlinarith

theorem fits_box {p q : Profile} {d : ℝ} (h : ∀ a b, |p a b - q a b| ≤ d) :
    ‖shrink d (sumPart p)‖ ≤ ‖sumPart q‖ := by
  apply norm_smallest
  · simp only [sumPart]
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (h true true),abs_le.mp (h false false)]
  simp only [sumPart]
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (h false true),abs_le.mp (h true false)]

theorem shrink_product {z w : ℂ} (p : productRegion z w) {d : ℝ} (h : 0 ≤ d) :
    productRegion (shrink d z) w := by
  have k : ‖shrink d z‖ ≤ ‖z‖ :=
    norm_smallest (by simpa using h) (by simpa using h)
  exact (add_le_add (Real.sqrt_le_sqrt k) (le_refl (Real.sqrt ‖w‖))).trans p

theorem shrink_error {d : ℝ} (h : 0 ≤ d) (p : Profile) (a b : Bool) :
    |p a b - prediction (shrink d (sumPart p)) (diffPart p) a b| ≤ d := by
  have e := congrFun (congrFun (encode p) a) b
  rw [← e]
  have x := trim_gap (sumPart p).re h
  have y := trim_gap (sumPart p).im h
  cases a <;> cases b <;> simp only [prediction,shrink] <;>
    rw [abs_le] <;> constructor <;> linarith [abs_le.mp x,abs_le.mp y]

end ClockNetwork.Intervene.PairTest
