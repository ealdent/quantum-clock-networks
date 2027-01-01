import TorusSectorNorm
import TorusOsgoodLeakage

/-! # Multiplication and orthogonal projection in the Gaussian representation -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Sector
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate Real
open Osgood (Probe)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

namespace Leakage
variable {κ : Type} [DecidableEq κ]

/-- Projection gives the closest analyzed vector, including for noninvariant symbols. -/
theorem best (P : Probe κ) (x y : Fock κ) :
    ‖P.residual x‖ ≤ ‖P.env.mult x - analyze κ y‖ := by
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (P.residual_orthogonal x (P.op x - y))
  rw [map_sub,show P.residual x + (analyze κ (P.op x) - analyze κ y) =
      P.env.mult x - analyze κ y by rw [Probe.residual,sub_add_sub_cancel]] at he
  simp only [← sq] at he
  exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq he.symm) (norm_nonneg _)

theorem compare (P Q : Probe κ) (x : Fock κ) :
    ‖P.residual x‖ ≤ ‖P.env.mult x - Q.env.mult x‖ + ‖Q.residual x‖ :=
  (best P x (Q.op x)).trans (norm_sub_le_norm_sub_add_norm_sub _ (Q.env.mult x) _)

/-- The square distance between two multipliers is a Husimi integral. -/
theorem distance_sq (P Q : Probe κ) (x : Fock κ) :
    ‖P.env.mult x - Q.env.mult x‖^2 =
      ∫ z, |P.value z - Q.value z|^2 * ‖analyze κ x z‖^2 ∂law κ := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_pow]
  change (RCLike.ofReal ‖P.env.mult x - Q.env.mult x‖ : ℂ)^2 = _
  rw [← inner_self_eq_norm_sq_to_K,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (P.env.mult x) (Q.env.mult x),P.env.mult_ae x,Q.env.mult_ae x]
    with z h hp hq
  rw [inner_self_eq_norm_sq_to_K,h,Pi.sub_apply,hp,hq,← sub_mul,norm_mul,← mul_pow,
    Complex.ofReal_pow]
  change (RCLike.ofReal (‖(P.value z : ℂ) - (Q.value z : ℂ)‖ * ‖analyze κ x z‖) : ℂ)^2 = _
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rfl

/-- The defect in multiplying two compressions only needs control of the right input. -/
theorem product_error (P Q : Probe κ) (x : Fock κ) :
    ‖P.op (Q.op x) - (P.product Q).op x‖ ≤ P.cap * ‖Q.residual x‖ := by
  rw [norm_sub_rev]
  let y := (P.product Q).op x - P.op (Q.op x)
  have he : ⟪P.residual y,Q.residual x⟫_ℂ = ⟪y,y⟫_ℂ := by
    change ⟪P.residual y,Q.env.mult x - analyze κ (Q.op x)⟫_ℂ = _
    rw [inner_sub_right,P.residual_orthogonal,sub_zero,P.residual_product,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply]
  have hp : ‖P.residual y‖ ≤ P.cap * ‖y‖ := by
    have h := best P y 0
    rw [map_zero,sub_zero] at h
    exact h.trans (P.env.bound y)
  have h := (norm_inner_le_norm (𝕜:=ℂ) (P.residual y) (Q.residual x)).trans
    (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  have ey : ‖⟪y,y⟫_ℂ‖ = ‖y‖^2 := by simp [inner_self_eq_norm_sq_to_K,norm_pow]
  rw [he,ey,sq,mul_comm P.cap,mul_assoc] at h
  by_cases hy : 0 < ‖y‖
  · exact le_of_mul_le_mul_left h hy
  exact (le_of_not_gt hy).trans (mul_nonneg ((abs_nonneg _).trans (P.bounded 0)) (norm_nonneg _))

/-- Apply a bounded multiplier to the right projection error, then project again. -/
theorem product_le (P Q : Probe κ) (x : Fock κ) :
    ‖(P.product Q).residual x‖ ≤ P.cap * ‖Q.residual x‖ + ‖P.residual (Q.op x)‖ := by
  refine (best (P.product Q) x (P.op (Q.op x))).trans
    ((norm_sub_le_norm_sub_add_norm_sub _ (P.env.mult (Q.op x)) _).trans
      (add_le_add ?_ le_rfl))
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  unfold Probe.residual
  filter_upwards [Lp.coeFn_sub ((P.product Q).env.mult x) (P.env.mult (Q.op x)),
    Lp.coeFn_sub (Q.env.mult x) (analyze κ (Q.op x)),(P.product Q).env.mult_ae x,
    P.env.mult_ae (Q.op x),Q.env.mult_ae x] with z he hr hfg hf hg
  rw [he,hr,Pi.sub_apply,Pi.sub_apply,hfg,hf,hg]
  simp only [Probe.env,Probe.product,Complex.ofReal_mul,
    mul_assoc,← mul_sub]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (P.bounded _) (norm_nonneg _)

theorem sum_le (R P Q : Probe κ) (h : ∀ z, R.value z = P.value z + Q.value z)
    (x : Fock κ) : ‖R.residual x‖ ≤ ‖P.residual x‖ + ‖Q.residual x‖ := by
  have he : R.env.mult x = P.env.mult x + Q.env.mult x := by
    apply Lp.ext
    filter_upwards [R.env.mult_ae x,P.env.mult_ae x,Q.env.mult_ae x,
      Lp.coeFn_add (P.env.mult x) (Q.env.mult x)] with z hr hp hq ha
    rw [ha,Pi.add_apply,hr,hp,hq]
    simp only [Probe.env,h,Complex.ofReal_add,add_mul]
  refine (best R x (P.op x + Q.op x)).trans ?_
  rw [he,map_add,add_sub_add_comm]
  exact norm_add_le _ _

theorem constant_le (P : Probe κ) (c : ℝ) (h : ∀ z, P.value z = c)
    (x : Fock κ) : ‖P.residual x‖ ≤ 0 := by
  have he : P.env.mult x = (c:ℂ) • analyze κ x := by
    apply Lp.ext
    filter_upwards [P.env.mult_ae x,Lp.coeFn_smul (c:ℂ) (analyze κ x)] with z hp ha
    rw [ha,Pi.smul_apply,hp,smul_eq_mul]
    simp only [Probe.env,h]
  refine (best P x ((c:ℂ) • x)).trans ?_
  rw [he,map_smul,sub_self,norm_zero]

#print axioms best
#print axioms compare
#print axioms distance_sq
#print axioms product_error
#print axioms product_le
end Leakage

end ADM.Quantum.AntiWick.Infinite.Packet.Sector
