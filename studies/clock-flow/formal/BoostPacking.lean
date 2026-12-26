import ClockFlow.Cells
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Boosted copies of a future receiver. Distinct copies in the
packing commute by the cone reconstructed from the inclusions. -/
noncomputable section
namespace ClockFlow.Broadcast
open Real Set Wedge
variable {a b c d m r s t R T w : ℝ} {k : ℕ}

def span (a b c d : ℝ) := max (log (c/a)) (log (d/b))

def rapidity (r : ℝ) (i : Fin k) := ((i.val:ℝ)-((k:ℝ)-1)/2)*r

theorem separation (h : 0 ≤ r) {i j : Fin k} (e : i < j) :
    rapidity r i + r ≤ rapidity r j := by
  have u : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from e)
  unfold rapidity
  nlinarith

theorem reach (h : 0 ≤ r) (i : Fin k) :
    2*|rapidity r i| ≤ ((k:ℝ)-1)*r := by
  have v : (i.val:ℝ)+1 ≤ k := by exact_mod_cast i.isLt
  have t : 0 ≤ (i.val:ℝ) := by positivity
  rw [rapidity,abs_mul,abs_of_nonneg h,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ h
  exact (by rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 2),abs_le]; constructor <;> linarith)

theorem axis (ha : 0<a) (hc : 0<c) (f : log (c/a) ≤ r) (p : s+r ≤ t) :
    exp s*c ≤ exp t*a := by
  rw [← div_le_iff₀ ha,mul_div_assoc,← exp_log (div_pos hc ha),← exp_add,exp_le_exp]
  linarith

variable {A : Type*} [Monoid A] {M : ℝ → ℝ → Set A}

def receive (M : ℝ → ℝ → Set A) (a b c d s : ℝ) :=
  cell M (exp s*a) (-(exp (-s)*d)) (exp s*c) (-(exp (-s)*b))

theorem spaced (o : Order M) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : 0 ≤ r) (f : span a b c d ≤ r) {i j : Fin k} (e : i < j) :
    receive M a b c d (rapidity r i) ⊆ (receive M a b c d (rapidity r j)).centralizer := by
  have l := separation h e
  apply o.localize
  · exact axis ha hc (le_max_left _ _ |>.trans f) l
  exact neg_le_neg (axis hb hd (le_max_right _ _ |>.trans f) (by linarith))

end ClockFlow.Broadcast
