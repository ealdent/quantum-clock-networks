import ModularTime.InternalSignal
import Mathlib.Analysis.Matrix

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

variable {R : Type*} [NormedRing R] [NormOneClass R]

theorem telescope (A B : R) {c : ℝ} (l : 1 ≤ c) (a : ‖A‖ ≤ c) (b : ‖B‖ ≤ c) (n : ℕ) :
    ‖A^n-B^n‖ ≤ n*c^n*‖A-B‖ := by
  have p : 0 ≤ c := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have e : A^(n+1)-B^(n+1) = (A^n-B^n)*A + B^n*(A-B) := by
      rw [pow_succ,pow_succ,sub_mul,mul_sub]
      abel
    rw [e,Nat.cast_succ]
    apply (norm_add_le _ _).trans
    refine (add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul ih a (norm_nonneg _) (by positivity)))
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_pow_le _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) b n).trans
          (pow_le_pow_right₀ l (Nat.le_succ n)))) (norm_nonneg _)))).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ring)

variable [NormedSpace ℝ R] {f g : ℝ → R} {v : R}

omit [NormOneClass R] in
theorem scaled (a : f 0 = 1) (h : HasDerivAt f v 0) (t : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ) • (f (t / n)-1)) atTop (𝓝 (t • v)) := by
  by_cases m : t = 0
  · simp [m,a]
  have k : Tendsto (fun n : ℕ => t / (n:ℝ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n p
    exact div_ne_zero m (Nat.cast_ne_zero.mpr p.ne')
  apply ((h.tendsto_slope_zero.comp k).const_smul t).congr
  intro n
  simp only [Function.comp_apply,zero_add,a,smul_smul,inv_div]
  rw [mul_div_cancel₀ _ m]

theorem control (a : f 0 = 1) (h : HasDerivAt f v 0) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, ‖f (t/n)‖ ≤ Real.exp ((‖t • v‖+1)/n) := by
  filter_upwards [eventually_gt_atTop 0,
    (scaled a h t).norm.eventually (gt_mem_nhds (lt_add_one _))] with n p e
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ) by positivity)] at e
  have m := norm_sub_norm_le (f (t/n)) 1
  rw [norm_one] at m
  apply le_trans _ (Real.add_one_le_exp _)
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_left m (Nat.cast_nonneg _)).trans e.le

theorem powers (a : f 0 = 1) (b : g 0 = 1) (h : HasDerivAt f v 0)
    (l : HasDerivAt g v 0) (t : ℝ) :
    Tendsto (fun n : ℕ => ‖f (t/n)^n-g (t/n)^n‖) atTop (𝓝 0) := by
  have e := ((scaled a h t).sub (scaled b l t)).norm.mul_const (Real.exp (‖t • v‖+1))
  simp only [sub_self,norm_zero,zero_mul,← smul_sub,sub_sub_sub_cancel_right,
    norm_smul,Real.norm_eq_abs] at e
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ e
  filter_upwards [eventually_gt_atTop 0,control a h t,control b l t] with n p u w
  apply (telescope _ _ (Real.one_le_exp_iff.mpr (by positivity)) u w n).trans
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ) by positivity)]
  exact le_of_eq (by ring)

/-- The two curves need agree only to first order. -/
theorem product_rule (a : f 0 = 1) (b : g 0 = 1) (h : HasDerivAt f v 0)
    (l : HasDerivAt g v 0) (m : ∀ s t, g (s+t) = g s * g t) (t : ℝ) :
    Tendsto (fun n : ℕ => f (t/n)^n) atTop (𝓝 (g t)) := by
  have k (x : ℝ) (n : ℕ) : g x ^ n = g (n*x) := by
    induction n with
    | zero => simp [b]
    | succ n ih => rw [pow_succ,ih,← m,Nat.cast_succ,add_mul,one_mul]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply (powers a b h l t).congr'
  filter_upwards [eventually_gt_atTop 0] with n p
  rw [k,mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity)]

end ModularTime.RayModel
end
