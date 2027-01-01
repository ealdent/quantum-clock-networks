import ConeTriangle

/-! # A factorial bound with no global growth hypothesis

Each application of the triangular integral gains two powers of the
characteristic separation and two factorial factors. The estimates
apply to both orders of the endpoints.
-/
noncomputable section
namespace ADM.Cone
open MeasureTheory Set Filter
open scoped Interval Topology
set_option maxHeartbeats 850000

theorem integrate_power {x y C : ℝ} (n : ℕ) {f : ℝ → ℂ}
    (h : ∀ b ∈ [[x,y]], ‖f b‖ ≤ C * |b-x|^n) :
    ‖∫ b in x..y, f b‖ ≤ C * (|y-x|^(n+1)/((n:ℝ)+1)) := by
  rw [← integral_pow_abs_sub_uIoc n, ← integral_const_mul,
    intervalIntegral.norm_integral_eq_norm_integral_uIoc]
  refine norm_integral_le_of_norm_le ?_ ?_
  · apply Continuous.integrableOn_Icc (by fun_prop) |>.mono_set
    exact Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with b hb
    exact h b (Ioc_subset_Icc_self hb)

theorem triangle_bound {a b x y C : ℝ} (n : ℕ) {F : Field}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (h : ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, ‖F (r,s)‖ ≤ C * |r-s|^n) :
    ‖triangle F (x,y)‖ ≤ C / ((n:ℝ)+1) * (|x-y|^(n+2)/((n:ℝ)+2)) := by
  rw [show (n:ℝ)+2 = ((n+1:ℕ):ℝ)+1 by push_cast; ring]
  apply integrate_power (x := y) (y := x) (n+1)
  intro r hr
  have hra := uIcc_subset_Icc hy hx hr
  rw [intervalIntegral.integral_symm, norm_neg,
    show C / ((n:ℝ)+1) * |r-y|^(n+1) = C * (|y-r|^(n+1)/((n:ℝ)+1)) by
      rw [abs_sub_comm y]; ring]
  apply integrate_power n
  intro s hs
  rw [abs_sub_comm s]
  exact h r hra s (uIcc_subset_Icc hra hy hs)

def op (P F : Field) : Field := -triangle (P*F)

def term (P D : Field) : ℕ → Field
  | 0 => D
  | n+1 => op P (term P D n)

theorem op_cont {P F : Field} (hp : Continuous P) (hf : Continuous F) :
    Continuous (op P F) := (triangle_cont (hp.mul hf)).neg

theorem term_cont {P D : Field} (hp : Continuous P) (hd : Continuous D) (n : ℕ) :
    Continuous (term P D n) := by
  induction n with
  | zero => exact hd
  | succ n ih => exact op_cont hp ih

def Bound (a b C : ℝ) (F : Field) : Prop := ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖F (x,y)‖ ≤ C

theorem term_bound {P D : Field} {a b C M : ℝ} (hM : 0 ≤ M) (hp : Bound a b M P)
    (hd : Bound a b C D) (n : ℕ) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖term P D n (x,y)‖ ≤ C * M^n / ((2*n).factorial : ℝ) * |x-y|^(2*n) := by
  induction n generalizing x y with
  | zero => simpa [term] using hd x hx y hy
  | succ n ih =>
    rw [term, op, Pi.neg_apply, norm_neg]
    refine le_trans (triangle_bound (2*n) (F := P*term P D n)
      (C := M * (C*M^n / ((2*n).factorial : ℝ))) hx hy ?_) (le_of_eq ?_)
    · intro r hr s hs
      rw [Pi.mul_apply, norm_mul, mul_assoc M]
      exact mul_le_mul (hp r hr s hs) (ih hr hs) (norm_nonneg _) hM
    · rw [show 2*(n+1) = 2*n+2 by omega, Nat.factorial_succ, Nat.factorial_succ,
        pow_succ M]
      push_cast
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

#print axioms integrate_power
#print axioms triangle_bound
#print axioms term_cont
#print axioms term_bound
end ADM.Cone
