import ChernHelicityCotton
import ChernHelicityModes
import HJTensorShift
import ShapeWitness

/-! # Spectrum on the two tensor polarizations and their quadratures

The eigenvalue sign belongs to the Chern–Simons Hessian. Its kinetic
self-pairing instead has a positive Hessian of order six. -/
noncomputable section
namespace ADM.Quantum.Chern.Helicity
open TorusSpace Wheeler HJ ADM.Chern
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value
open ShiftBound (partner partner_eval d_mode d_partner)

theorem third_quadrature (k : ℕ) (a b : ℝ) :
    third (quadrature k a b) = (k:ℝ)^3 • quadrature k (-b) a := by
  rw [third,d2]
  apply eval_ext
  intro x
  simp only [quadrature,map_add,Derivation.map_smul,d_mode,d_partner,map_smul,smul_eq_mul]
  ring

private theorem pack_shear (a : ℝ) (x y : R) :
    pack (shear (a • x) (a • y),0) = a • pack (shear x y,0) := by
  rw [← packLinear_apply,← packLinear_apply,← map_smul]
  apply congrArg packLinear
  apply Prod.ext
  · change shear (a • x) (a • y) = a • shear x y
    funext i j
    fin_cases i <;> fin_cases j <;> simp [shear]
  · exact (smul_zero a).symm

theorem direction_scale (k : ℕ) (r a b c d : ℝ) :
    direction k (r*a) (r*b) (r*c) (r*d) = r • direction k a b c d := by
  simp only [direction,tensor,quadrature,mul_smul,← smul_add,pack_shear]

theorem hessian_mode_field (k : ℕ) (a b c d : ℝ) :
    region.hess (flat 0) label (direction k a b c d) =
      (k:ℝ)^3 • direction k d (-c) (-b) a := by
  have e : -(quadrature k (-d) c) = quadrature k d (-c) := by
    simp [quadrature,add_comm]
  rw [direction,tensor,hessian_shear_field (axial_quadrature _ _ _) (axial_quadrature _ _ _),
    third_quadrature,third_quadrature,← smul_neg,e,pack_shear]
  rfl

theorem circular_eigen (k : ℕ) {e : ℝ} (he : e^2 = 1) :
    region.hess (flat 0) label (circular k e) = ((k:ℝ)^3 * e) • circular k e := by
  rw [circular,hessian_mode_field,mul_smul,← direction_scale k e,neg_zero,mul_one,mul_zero,
    ← sq e,he]

theorem circular_not_shift {k : ℕ} (hk : 0 < k) (e : ℝ) (X : Vec R) :
    circular k e ≠ (tangent X).X (flat 0) := by
  have hn : direction k 1 0 0 e ≠ 0 := by
    intro h
    have hc : quadrature k 1 0 = 0 := congrFun h (some (1,1))
    have hv := congrArg (eval 0) hc
    simp [quadrature,partner_eval] at hv
  intro h
  unfold circular at h
  have he := potential_hessian k 1 0 0 e
  rw [h,U_hess_shift,← h] at he
  exact smul_ne_zero (by positivity : (k:ℝ)^2 / 2 ≠ 0) hn he.symm

theorem circular_distinct_mod_shift {k : ℕ} (hk : 0 < k) (X : Vec R) :
    circular k 1 - circular k (-1) ≠ (tangent X).X (flat 0) := by
  intro h
  unfold circular at h
  have he := congrArg (region.hess (flat 0) (HJ.U 1)) h
  rw [map_sub,potential_hessian,potential_hessian,U_hess_shift,sub_eq_zero] at he
  have ht : direction k 1 0 0 1 = direction k 1 0 0 (-1) := smul_right_injective _ (by positivity : (k:ℝ)^2 / 2 ≠ 0) he
  have e : quadrature k 0 1 = quadrature k 0 (-1) := congrFun ht (some (1,2))
  simp only [quadrature,zero_smul,zero_add] at e
  exact (show (1:ℝ) ≠ -1 by norm_num) (smul_left_injective ℝ (mode_ne_zero hk) e)

theorem paired_hessian (k : ℕ) (a b c d : ℝ) :
    hessianAt (flat 0) (pairAt 1 (ofLabel label) (ofLabel label)) (direction k a b c d) =
      (2 * (k:ℝ)^6) • direction k a b c d := by
  have hz : momentumAt (flat 0) (ofLabel label) = 0 := by
    rw [momentumAt_label]
    exact ShapeTime.flat_momentum 0
  have hH (a b c d : ℝ) :
      hessianAt (flat 0) (ofLabel label) (direction k a b c d) =
        (k:ℝ)^3 • direction k d (-c) (-b) a := by
    rw [hessianAt_label]
    exact hessian_mode_field k a b c d
  have hK (a b c d : ℝ) :
      (kernel 1).A (flat 0) (direction k a b c d) = direction k a b c d :=
    kernel_traceless (transverse k a b c d).2.1
  rw [hessianAt_pair _ _ _ _ hz hz,hH,map_smul,hK,map_smul,hH,neg_neg,neg_neg,
    smul_smul,← two_smul ℝ,smul_smul]
  rw [show 2 * ((k:ℝ)^3 * (k:ℝ)^3) = 2 * (k:ℝ)^6 by ring]

#print axioms hessian_mode_field
#print axioms circular_eigen
#print axioms circular_not_shift
#print axioms circular_distinct_mod_shift
#print axioms paired_hessian
end ADM.Quantum.Chern.Helicity
