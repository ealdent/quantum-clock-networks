import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
open Real Set MeasureTheory
namespace Access

/-- No uniform rest-energy margin at fixed masses on an ordinary end. -/
theorem ceiling (r v l w m : ℝ) (hr : 43 ≤ r) (hl : 0 ≤ l) (hw : 0 ≤ w)
    (ein : l^2=v^2+r^2-0.016) (eout : w^2=v^2+r^2-0.16)
    (jump : m=l-w) : 0 ≤ m ∧ m*r ≤ 0.08 := by
  have a : 0.9*r ≤ l := by nlinarith
  have b : 0.9*r ≤ w := by nlinarith
  have c : 0 ≤ m := by nlinarith
  have d : m*(l+w)=0.144 := by rw [jump]; nlinarith
  exact ⟨c,by nlinarith [mul_le_mul_of_nonneg_left (show 1.8*r ≤ l+w by linarith) c]⟩

def W (u j : ℝ) := 0.144^2/(4*j^2)-1 + 0.088*u^2 + j^2/4*u^4
def f (u j : ℝ) := 1/√(W u j)

theorem slope (u j : ℝ) (lo : 0 < j) (hi : j ≤ 0.063) :
    0.25 ≤ W u j ∧ 0 ≤ f u j ∧ f u j ≤ 2 := by
  have a : 1.25 ≤ 0.144^2/(4*j^2) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have h : 0.25 ≤ W u j := by
    unfold W
    nlinarith [show 0 ≤ j^2/4*u^4 by positivity]
  have b := le_sqrt_of_sq_le (show 0.5^2 ≤ W u j by linarith)
  unfold f
  exact ⟨h,by positivity,(div_le_iff₀ (by linarith)).mpr (by linarith)⟩

/-- Any two eigenvalues, even of a reader that changes its basis. -/
theorem diameter (u a b : ℝ) (pa : 0 < a) (hab : a ≤ b) (ub : b ≤ 0.063) :
    0 ≤ (∫ j in a..b, f u j)/0.000001 ∧
    (∫ j in a..b, f u j)/0.000001 ≤ 126000 := by
  have hc : ContinuousOn (f u) (uIcc a b) := by
    have hh (x) (hx : x ∈ uIcc a b) : 0 < x ∧ x ≤ 0.063 := by
      rw [uIcc_of_le hab] at hx
      exact ⟨pa.trans_le hx.1,hx.2.trans ub⟩
    apply ContinuousOn.div continuousOn_const _
      (fun x hx => (sqrt_pos.mpr (by linarith [(slope u x (hh x hx).1 (hh x hx).2).1])).ne')
    unfold W
    have nz : ∀ j ∈ uIcc a b, 4*j^2 ≠ (0:ℝ) := by
      intro j hj
      have := (hh j hj).1
      positivity
    fun_prop (disch := first | exact nz | exact nz _ _)
  have h := intervalIntegral.integral_mono_on (μ:=volume) hab hc.intervalIntegrable
    (intervalIntegrable_const (c:=(2:ℝ))) (fun j hj =>
       (slope _ _ (pa.trans_le hj.1) (hj.2.trans ub)).2.2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  have k := intervalIntegral.integral_nonneg (μ:=volume) hab (f:=f u)
    (fun j hj => (slope _ _ (pa.trans_le hj.1) (hj.2.trans ub)).2.1)
  constructor
  · exact div_nonneg k (by norm_num)
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.000001)]
    exact h.trans (by linarith)

/-- A new local answer without a previous bias cannot beat this
    envelope if both candidate probabilities have the stated drift. -/
theorem late (R u p q t : ℝ) (hu : 0 ≤ u)
    (hp : |p-t| ≤ 63000*(1/R-u)) (hq : |q-t| ≤ 63000*(1/R-u)) :
    1/2+|p-q|/2 ≤ 1/2+63000/R := by
  have h : |p-q| ≤ 2*63000*(1/R-u) := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hp,abs_le.mp hq]
  have b : 63000*(1/R) = 63000/R := by ring
  linarith

/-- An infinite collection of disjoint radial bands cannot each
    support a fixed positive amount of distinguishability. -/
theorem budget (x : ℕ → ℝ) (gain : ℕ → ℝ) (n : ℕ)
    (h : ∀ i, gain i ≤ 63000*(x i-x (i+1))) :
    ∑ i ∈ Finset.range n, gain i ≤ 63000*(x 0-x n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [h n]

/-- The smooth contact replaces the hinge t₊ with δ log(1+exp(t/δ)).
    Pairing the integral on either side of the hinge yields the kernel
    δ exp(-|t|/δ). -/
theorem soft (t d : ℝ) (hd : 0 < d) :
    0 ≤ d*log (1+exp (t/d))-max t 0 ∧
    d*log (1+exp (t/d))-max t 0 ≤ d*exp (-|t|/d) := by
  have aux (x : ℝ) : 0 ≤ d*log (1+exp x) ∧ d*log (1+exp x) ≤ d*exp x := by
    refine ⟨mul_nonneg hd.le (log_nonneg (by linarith [exp_pos x])),?_⟩
    apply mul_le_mul_of_nonneg_left _ hd.le
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+exp x)]
  rcases le_total t 0 with h | h
  · rw [max_eq_right h,abs_of_nonpos h,neg_neg,sub_zero]
    exact aux _
  · have z : log (1+exp (t/d)) = t/d + log (1+exp (-t/d)) := by
      rw [show 1+exp (t/d) = exp (t/d)*(1+exp (-t/d)) by
        rw [neg_div,exp_neg,mul_add,mul_one,mul_inv_cancel₀ (exp_pos _).ne',add_comm],
        log_mul (exp_pos _).ne' (by positivity),log_exp]
    rw [max_eq_left h,abs_of_nonneg h,z,mul_add,mul_div_cancel₀ _ hd.ne',add_sub_cancel_left]
    exact aux _

/-- Three sign memory, one through all three pairs, smoothing δ=1/1000.
    Bound applies on any subinterval of the entire expanding branch. -/
theorem smoothBudget (length dim n : ℝ) (ul : length ≤ 2.49)
    (pd : 0 ≤ dim) (ud : dim ≤ 3) (pn : 0 ≤ n) (un : n ≤ 3) :
    length*2*dim*n*4*0.001^2/3 ≤ 0.000060 := by
  have a := mul_le_mul ul ud pd (by norm_num)
  have b := mul_le_mul a un pn (by norm_num)
  linarith

#print axioms ceiling
#print axioms slope
#print axioms diameter
#print axioms late
#print axioms budget
#print axioms soft
#print axioms smoothBudget
end Access
