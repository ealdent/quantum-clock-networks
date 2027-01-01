import TorusSharpRecover

/-! # A pointwise polynomial error transfers with its original norm constant -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set Polynomial
open scoped Topology InnerProductSpace
open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

variable {a b k h : ℝ} {i : Fin 5} {A : Detector} {L : Op D} {ha : 0 < a}

open MeasureTheory

private theorem one_polynomial_pos (p : Polynomial ℝ)
    (hp : ∀ t, 0 ≤ p.eval (smear (meter a k) t)) (v : Fock Unit) :
    0 ≤ (⟪v,aeval (oneMeter ha k) p v⟫_ℂ).re := by
  change 0 ≤ RCLike.re ⟪v,aeval (oneMeter ha k) p v⟫_ℂ
  rw [← transform.inner_map_map v,L2.inner_def,← integral_re
    (L2.integrable_inner (𝕜:=ℂ) (transform v) (transform (aeval (oneMeter ha k) p v)))]
  apply integral_nonneg_of_ae
  filter_upwards [transform_polynomial (meter_continuous a k) (meter_bound ha k) p v]
    with t ht
  change 0 ≤ (⟪transform v t,transform (aeval (oneMeter ha k) p v) t⟫_ℂ).re
  change transform (aeval (oneMeter ha k) p v) t =
    Complex.ofReal (p.eval (smear (meter a k) t)) * transform v t at ht
  rw [ht,← smul_eq_mul,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  have h : (⟪transform v t,transform v t⟫_ℂ).re = ‖transform v t‖^2 :=
    by simpa only [RCLike.re_to_complex] using
      (inner_self_eq_norm_sq (𝕜:=ℂ) (transform v t))
  rw [h]
  exact mul_nonneg (hp t) (sq_nonneg _)

namespace Reading
variable (R : Reading ha k i A L b)
include R in
theorem polynomial_nonneg (p : Polynomial ℝ)
    (hp : ∀ t, 0 ≤ p.eval (smear (meter a k) t)) (x : ↥neutral) :
    0 ≤ (⟪x,aeval A.act p x⟫_ℂ).re :=
  positive_of_fibers R.sector R.dense (aeval A.act p)
    (polynomial_self (physical_selfAdjoint _ _ _ A.invariant) p)
    (fun _ => aeval (oneMeter ha k) p)
    (fun μ => intertwine (R.sector μ) _ _ (R.maps μ) p)
    (fun _ => one_polynomial_pos p hp) x

private theorem square_expectation (A : Detector) (p : Polynomial ℝ) (x : ↥neutral) :
    (⟪x,aeval A.act (p^2) x⟫_ℂ).re = ‖aeval A.act p x‖^2 := by
  have hs : IsSelfAdjoint (aeval A.act p) :=
    polynomial_self (physical_selfAdjoint _ _ _ A.invariant) p
  have hi : ⟪aeval A.act p x,aeval A.act p x⟫_ℂ = ⟪x,aeval A.act p (aeval A.act p x)⟫_ℂ :=
    hs.isSymmetric _ _
  rw [map_pow,sq,ContinuousLinearMap.mul_apply,← hi]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) _

private theorem const_times (A : Detector) (x : ↥neutral) (r : ℝ) (p : Polynomial ℝ) :
    (⟪x,aeval A.act (C r * p) x⟫_ℂ).re = r * (⟪x,aeval A.act p x⟫_ℂ).re := by
  rw [map_mul,aeval_C,Algebra.algebraMap_eq_smul_one,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,← Complex.coe_smul,
      inner_smul_right]
  simp [Complex.mul_re]

private theorem constant (A : Detector) (x : ↥neutral) (r : ℝ) :
    (⟪x,aeval A.act (C r) x⟫_ℂ).re = r * ‖x‖^2 := by
  simpa only [mul_one,map_one,ContinuousLinearMap.one_apply,show (⟪x,x⟫_ℂ).re = ‖x‖^2 from
    inner_self_eq_norm_sq (𝕜:=ℂ) _] using const_times A x r 1

private theorem unweight {u v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : ∀ r s : ℝ, 0 < r → 0 < s → r*s*u^2 ≤ (r+s)*(r*v^2 + s*w^2)) :
    u ≤ v+w := by
  by_contra! hlt
  let r := (u-v+w)/2
  let s := (u+v-w)/2
  have hr : w < r := by dsimp [r]; linarith
  have hs : v < s := by dsimp [s]; linarith
  have hu : u = r+s := by dsimp [r,s]; ring
  have hr' := hw.trans_lt hr
  have hs' := hv.trans_lt hs
  have hp := h r s hr' hs'
  refine hp.not_gt ?_
  calc
    (r+s)*(r*v^2 + s*w^2) < (r+s)*(r*s^2 + s*r^2) :=
      mul_lt_mul_of_pos_left (add_lt_add
        (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs hv (by decide : 2 ≠ 0)) hr')
        (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hr hw (by decide : 2 ≠ 0)) hs'))
        (add_pos hr' hs')
    _ = r*s*u^2 := by rw [hu]; ring

include R in
/-- The error is uniform over arbitrary neutral superpositions. The invariant
oscillator fibers need not be mutually orthogonal. -/
theorem polynomial_compare {p q : Polynomial ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hp : ∀ t, |p.eval (smear (meter a k) t)| ≤ |q.eval (smear (meter a k) t)| + δ)
    (x : ↥neutral) :
    ‖aeval A.act p x‖ ≤ ‖aeval A.act q x‖ + δ * ‖x‖ := by
  apply unweight (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))
  intro r s hr hs
  let D : Polynomial ℝ := C (r+s) * (C r * q^2 + C (s*δ^2)) - C (r*s) * p^2
  have hD (t : ℝ) : 0 ≤ D.eval (smear (meter a k) t) := by
    simp only [D,eval_sub,eval_add,eval_mul,eval_pow,eval_C]
    rw [sub_nonneg]
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hp t) 2)
      (mul_pos hr hs).le
    rw [sq_abs] at hh
    refine hh.trans ?_
    rw [← sq_abs (q.eval _)]
    nlinarith only [sq_nonneg (r*|q.eval (smear (meter a k) t)| - s*δ)]
  have he := R.polynomial_nonneg D hD x
  dsimp only [D] at he
  rw [map_sub,ContinuousLinearMap.sub_apply,inner_sub_right,
      Complex.sub_re,const_times,const_times,map_add,ContinuousLinearMap.add_apply,
      inner_add_right,Complex.add_re,const_times,constant,square_expectation,
      square_expectation,sub_nonneg] at he
  rw [mul_pow]
  simpa only [mul_assoc] using he

end Reading

#print axioms Reading.polynomial_nonneg
#print axioms Reading.polynomial_compare
end ADM.Quantum.Sharp.Free
