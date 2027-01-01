import HJCharacteristic
import HJTensorTest

/-!
# The inverse DeWitt metric on the rescaled tensor directions

The metric scales by exp s. The spatial length factor is exp (s/2).
A dual mode uses the inverse metric scaling to preserve its pairing
with the comoving perturbation.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

variable (s : ℝ) (k : ℕ) (b d : ℝ)

theorem scaledOrigin_q :
    (g (rescale s background)).q = constR R (Real.exp s) • delta := by
  funext i j
  exact Algebra.smul_def (Real.exp s) ((delta : Tensor R) i j)

theorem scaledOrigin_v :
    (g (rescale s background)).v = constR R (Real.exp (3*s/2)) := by
  apply eval_ext
  intro x
  change Real.sqrt (eval x (det (g (rescale s background)).q)) = Real.exp (3*s/2)
  have e : eval x (constR R (Real.exp s)) = Real.exp s := rfl
  rw [scaledOrigin_q]
  have h : eval x (det (constR R (Real.exp s) • (delta : Tensor R))) =
      (Real.exp (3*s/2))^2 := by
    simp [det, delta, e, pow_two, ← Real.exp_add]
    ring_nf
  rw [h, Real.sqrt_sq (Real.exp_pos _).le]

theorem scaledOrigin_w :
    (g (rescale s background)).w = constR R (Real.exp (-(3*s/2))) := by
  have h := (g (rescale s background)).volume
  rw [scaledOrigin_v] at h
  apply eval_ext
  intro x
  have e := congrArg (eval x) h
  rw [map_mul, map_one] at e
  apply mul_left_cancel₀ (Real.exp_pos (3*s/2)).ne'
  change Real.exp (3*s/2) * _ = Real.exp (3*s/2) * Real.exp (-(3*s/2))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact e

theorem scaled_traceless {h : Tensor R} (ht : pair delta h = 0) :
    (kernel 1).A (rescale s background) (pack (h,0)) =
      Real.exp (s/2) • pack (h,0) := by
  have mul : constR R (Real.exp (-(3*s/2))) *
      (constR R (Real.exp s) * constR R (Real.exp s)) = constR R (Real.exp (s/2)) := by
    rw [constR, constR, constR, ← map_mul, ← map_mul, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [kernel_A, unpack_pack, ← packLinear_apply, ← packLinear_apply, ← map_smul]
  apply congrArg packLinear
  rw [Symbol.A_eq, Symbol.K, scaledOrigin_w, scaledOrigin_q, ADM.scale_pair, ht, mul_zero,
    mul_zero, zero_smul, sub_zero, both_act, transpose_scale, scale_act, act_scale, act_scale,
    ← both_act, delta_both, one_mul, mul_zero, smul_smul _ _ h, smul_smul, mul, Symbol.real_scale]
  simp only [Prod.smul_mk, smul_zero]

def tensorDual : Fields J := Real.exp (-s) • polarizedMode k b d

theorem stretch_polarized :
    stretch s (polarizedMode k b d) = Real.exp s • polarizedMode k b d := by
  funext j
  cases j with
  | none => exact (smul_zero (Real.exp s) : Real.exp s • (0 : R) = 0).symm
  | some i => rfl

theorem tensorDual_push :
    (kernel 1).A (rescale s background) (tensorDual s k b d) =
      ((Real.exp (s/2))^3)⁻¹ • stretch s (polarizedMode k b d) := by
  have h : (kernel 1).A (rescale s background) (polarizedMode k b d) =
      Real.exp (s/2) • polarizedMode k b d := scaled_traceless s (polarization_trace k b d)
  rw [tensorDual, map_smul, h, stretch_polarized, smul_smul, smul_smul,
    ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
  ring_nf

theorem tensorDual_pair (v : Fields J) (hv : v none = 0) :
    pairing (tensorDual s k b d) (stretch s v) = pairing (polarizedMode k b d) v := by
  have h : stretch s v = Real.exp s • v := by
    funext j
    cases j with
    | none =>
      change v none = Real.exp s • v none
      rw [hv, smul_zero]
    | some i => rfl
  rw [h, tensorDual, map_smul pairing, LinearMap.smul_apply, map_smul, smul_smul,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

theorem tensorDual_unit (hk : 0 < k) (hu : b^2+d^2 = 1) :
    pairing (tensorDual s k b d) (stretch s (polarizedMode k b d)) = 1 := by
  rw [tensorDual_pair s k b d _ rfl, polarizedMode_pairing hk, ← pow_two, ← pow_two, hu]

theorem tensorDual_kinetic (hk : 0 < k) (hu : b^2+d^2 = 1) :
    pairing (tensorDual s k b d)
      ((kernel 1).A (rescale s background) (tensorDual s k b d)) =
      ((Real.exp (s/2))^3)⁻¹ := by
  rw [tensorDual_push, map_smul, tensorDual_unit s k b d hk hu, smul_eq_mul, mul_one]

#print axioms scaledOrigin_q
#print axioms scaledOrigin_v
#print axioms scaledOrigin_w
#print axioms scaled_traceless
#print axioms stretch_polarized
#print axioms tensorDual_push
#print axioms tensorDual_pair
#print axioms tensorDual_unit
#print axioms tensorDual_kinetic
end ADM.Quantum.HJ
