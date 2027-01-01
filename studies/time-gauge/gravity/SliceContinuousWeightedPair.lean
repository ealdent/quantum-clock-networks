import SliceContinuousWeightedOrder

/-! # Positivity for two readings combined with three Hilbert vectors -/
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

/-- The square of the formal vector field f x + g y - z. -/
def pairVariance (f g h : C(Ω,ℝ)) (x y z : E) : ℝ :=
  D.variance f h x z + D.form (h*g*g) y y +
    2 * (D.form (h*g*f) x y - D.form (h*g) y z)

private def moment (f g : C(Ω,ℝ)) (R n : ℝ) (h : C(Ω,ℝ)) (x y z : E) : ℝ :=
  D.variance f h x z + n*(n-1)*D.form (h*g*g) y y +
    2*n*(D.form (h*g*f) x y - D.form (h*g) y z) + n*R^2*D.form h y y

/-- Keep f fixed and resolve g as a second sequence of two-outcome draws. -/
private theorem step (f g h : C(Ω,ℝ)) (R n : ℝ) (x y z : E) :
    D.moment f g R n (R • h + h*g) x y (z + (-R) • y) +
    D.moment f g R n (R • h - h*g) x y (z + R • y) =
      2 * R * D.moment f g R (n+1) h x y z := by
  simp only [moment,variance,add_mul,sub_mul,smul_mul_assoc,form_add,form_sub,form_smul,
    form_add_left,form_add_right,form_smul_left,form_smul_right,D.form_symm (h*g) z y]
  ring

private theorem moment_nonneg (f g : C(Ω,ℝ)) (x y : E) {R : ℝ} (hr : 0 < R)
    (hg : ‖g‖ ≤ R) (n : ℕ) (h : C(Ω,ℝ)) (hh : ∀ w, 0 ≤ h w) (z : E) :
    0 ≤ D.moment f g R n h x y z := by
  induction n generalizing h z with
  | zero => simpa only [moment,Nat.cast_zero,zero_mul,mul_zero,add_zero]
      using D.variance_nonneg f h hh x z
  | succ n ih =>
    have hp (w : Ω) : 0 ≤ (R • h + h*g) w := by
      change 0 ≤ R * h w + h w * g w
      rw [mul_comm R,← mul_add]
      exact mul_nonneg (hh w) (by linarith [g.neg_norm_le_apply w])
    have hm (w : Ω) : 0 ≤ (R • h - h*g) w := by
      change 0 ≤ R * h w - h w * g w
      rw [mul_comm R,← mul_sub]
      exact mul_nonneg (hh w) (sub_nonneg.mpr ((g.apply_le_norm w).trans hg))
    have he := add_nonneg (ih _ hp (z + (-R) • y)) (ih _ hm (z + R • y))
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

theorem pairVariance_nonneg (f g h : C(Ω,ℝ)) (hh : ∀ w, 0 ≤ h w) (x y z : E) :
    0 ≤ D.pairVariance f g h x y z := by
  let R := ‖g‖ + 1
  refine leading (B:=R^2*D.form h y y-D.form (h*g*g) y y) fun n => ?_
  have hr : 0 < R := by unfold R; positivity
  have hg : ‖g‖ ≤ R := le_add_of_nonneg_right zero_le_one
  refine (D.moment_nonneg f g ((n:ℝ) • x) y hr hg n h hh ((n:ℝ) • z)).trans_eq ?_
  simp only [moment,pairVariance,variance,form_smul_left,form_smul_right]
  ring

#print axioms pairVariance_nonneg
end Readout
end ADM.Slice.ContinuousMeter
