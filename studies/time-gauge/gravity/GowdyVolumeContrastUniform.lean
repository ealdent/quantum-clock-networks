import GowdyVolumeContrastBase

/-! # The uniform preparation has nonpositive relative acceleration

Both momentum differences vanish on the constant wave. The moving
potential adds a nonnegative field-gradient square, which must be
retained when comparing the accelerations.
-/

noncomputable section
namespace ADM.Gowdy.VolumeContrast
open Filter Set VolumeGraph VolumeRotor VolumeTrial VolumeAccel
open VolumePhase (μ action)
open VolumeProp (Model U)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1500000
set_option maxRecDepth 3400
set_option synthInstance.maxHeartbeats 380000
set_option synthInstance.maxSize 3600

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ}
local notation "L" => lattice N m δ η hbar
local notation "A" => regulator N m δ η hbar
local notation "B" => VolumeMoving.physical L
local notation "v" => state N m 2 2 hbar
local notation "w" => state N m 0 0 hbar

theorem uniform_value (hbar : ℝ) (c d : Config N m) :
    (state N m 0 0 hbar).val c = (state N m 0 0 hbar).val d := by
  simp only [state_apply, VolumeTrial.amplitude, profile, tent, radius, zero_mul]

theorem uniform_momenta (i : ZMod N) :
    (L).p i (w).val = 0 ∧ (L).M i (w).val = 0 := by
  constructor
  · ext c
    rw [p_apply, uniform_value hbar _ (c - kick i (1,0)), sub_self, mul_zero, PiLp.zero_apply]
  ext c
  rw [M_apply, uniform_value hbar _ (c - kick i (0,1)), sub_self, mul_zero, PiLp.zero_apply]

theorem uniform_drift :
    ⟪(w).val, P L (C L 0 (w).val) - C L 0 (P L (w).val)⟫_ℂ = 0 := by
  have hp : P L (w).val = 0 := by
    rw [P, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]
    simp only [fun i => (uniform_momenta (δ := δ) (η := η) (hbar := hbar)
      (N := N) (m := m) i).1, Finset.sum_const_zero, smul_zero]
  rw [hp, map_zero, sub_zero]
  exact ((P_sa L).isSymmetric (w).val (C L 0 (w).val)).symm.trans
    (by change ⟪P L (w).val, C L 0 (w).val⟫_ℂ = 0; rw [hp, inner_zero_left])

theorem uniform_comparison :
    mean (growing L) (w).val ≤ mean (VolumeMoving.V L) (w).val := by
  rw [mean, mean, growing, VolumeMoving.V, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, ← Complex.coe_smul, ← Complex.coe_smul,
    inner_smul_right, inner_smul_right, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, inner_sum, inner_sum,
    Complex.re_sum, Complex.re_sum]
  have hn := spacing_pos N
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  rw [movingPart, VolumeMoving.potential, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.add_apply, inner_add_right, inner_add_right, Complex.add_re, Complex.add_re,
    add_le_add_iff_left, square_inner, square_inner, ContinuousLinearMap.mul_apply,
    (uniform_momenta (δ := δ) (η := η) (hbar := hbar) (N := N) (m := m) i).2, map_zero, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
  exact sq_nonneg _

theorem uniform_kick : kickGap N m δ η hbar (w) ≤ 0 := by
  rw [kick_formula (δ := δ) (η := η) (hbar := hbar) (state N m 0 0 hbar)
    (uniform_drift (δ := δ) (η := η) (hbar := hbar))]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr
      (uniform_comparison (δ := δ) (η := η) (hbar := hbar) (N := N) (m := m))))
    (sq_nonneg _)

#print axioms uniform_value
#print axioms uniform_momenta
#print axioms uniform_drift
#print axioms uniform_comparison
#print axioms uniform_kick

end ADM.Gowdy.VolumeContrast
