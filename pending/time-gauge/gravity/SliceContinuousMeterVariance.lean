import SliceContinuousMeterForm

/-! # Weighted quadratic positivity by an elementary two-outcome induction -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Pair
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1500000

namespace Readout
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (D : Readout Ω E)

private def moment (f : C(Ω,ℝ)) (R n : ℝ) (g : C(Ω,ℝ)) (x y : E) : ℝ :=
  n*(n-1)*D.form (g*f*f) x x - 2*n*D.form (g*f) x y +
    D.form g y y + n*R^2*D.form g x x

/-- Add one draw of size ±R with unnormalized weights R±f. The terms
of degree three in f cancel. This identity uses only linearity and symmetry. -/
private theorem step (f g : C(Ω,ℝ)) (R n : ℝ) (x y : E) :
    D.moment f R n (R • g + g*f) x (y + (-R) • x) +
    D.moment f R n (R • g - g*f) x (y + R • x) =
      2 * R * D.moment f R (n+1) g x y := by
  simp only [moment,add_mul,sub_mul,smul_mul_assoc,form_add,form_sub,form_smul,
    form_add_left,form_add_right,form_smul_left,form_smul_right,
    D.form_symm g y x,D.form_symm (g*f) y x]
  ring

private theorem moment_nonneg (f : C(Ω,ℝ)) (x : E) {R : ℝ} (hr : 0 < R) (hf : ‖f‖ ≤ R)
    (n : ℕ) (g : C(Ω,ℝ)) (hg : ∀ w, 0 ≤ g w) (y : E) :
    0 ≤ D.moment f R n g x y := by
  induction n generalizing g y with
  | zero => simpa only [moment,Nat.cast_zero,zero_mul,mul_zero,sub_zero,zero_add,add_zero]
      using D.pos g hg y
  | succ n ih =>
    have hp (w : Ω) : 0 ≤ (R • g + g*f) w := by
      change 0 ≤ R * g w + g w * f w
      rw [mul_comm R,← mul_add]
      exact mul_nonneg (hg w) (by linarith [f.neg_norm_le_apply w])
    have hm (w : Ω) : 0 ≤ (R • g - g*f) w := by
      change 0 ≤ R * g w - g w * f w
      rw [mul_comm R,← mul_sub]
      exact mul_nonneg (hg w) (sub_nonneg.mpr ((f.apply_le_norm w).trans hf))
    have he := add_nonneg (ih _ hp (y + (-R) • x)) (ih _ hm (y + R • x))
    rw [step] at he
    rw [Nat.cast_succ]
    exact nonneg_of_mul_nonneg_right he (by positivity)

private theorem leading {A B : ℝ} (h : ∀ n : ℕ, 0 ≤ (n:ℝ)^2*A + n*B) :
    0 ≤ A := by
  by_contra! hn
  obtain ⟨n,hu⟩ := exists_nat_gt (max 0 (B / -A))
  have hp : 0 < (n:ℝ) := (le_max_left _ _).trans_lt hu
  have hb := (div_lt_iff₀ (neg_pos.mpr hn)).mp ((le_max_right _ _).trans_lt hu)
  nlinarith only [h n, mul_lt_mul_of_pos_left hb hp]

/-- The weight g may be any nonnegative continuous function. -/
theorem variance_nonneg (f g : C(Ω,ℝ)) (hg : ∀ w, 0 ≤ g w) (x y : E) :
    0 ≤ D.variance f g x y := by
  let R := ‖f‖ + 1
  refine leading (B:=R^2*D.form g x x-D.form (g*f*f) x x) fun n => ?_
  have hr : 0 < R := by unfold R; positivity
  have hf : ‖f‖ ≤ R := le_add_of_nonneg_right zero_le_one
  refine (D.moment_nonneg f x hr hf n g hg ((n:ℝ) • y)).trans_eq ?_
  simp only [moment,variance,form_smul_left,form_smul_right]
  ring

#print axioms variance_nonneg
end Readout
end ADM.Slice.ContinuousMeter
