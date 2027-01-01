import GowdyVolumeNarrowBase

/-! # The two spatial differences on the narrow product

The total gradient form falls at least as fast as R⁻². This estimate
is independent of both field meshes and the quantization parameter. -/
noncomputable section
namespace ADM.Gowdy.VolumeNarrow
open VolumeRotor
open VolumeTrial (product product_support)
open VolumeGraph (fixed spacing spacing_pos spacing_cover diff square square_inner)
open VolumeMoving (physical physicalT physicalV)
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1250000
set_option maxRecDepth 3400

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η R : ℝ} (hbar : ℝ)
local notation "A" => lattice N m δ η hbar
local notation "X" => product N m (R*δ) (R*η)
local notation "v" => state N m δ η hbar R

private theorem diff_bound {U : ZMod N → SiteOp N m} (hR : 0 < R)
    (h : ∀ i, ‖U i (X)‖ ≤ 2/R*‖X‖) (i : ZMod N) :
    ‖diff U i (X)‖ ≤ 4/R*(‖X‖ / spacing N) := by
  have hs := spacing_pos N
  rw [diff,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (h (i+1)) (h i))) (inv_pos.mpr hs).le).trans_eq ?_
  field_simp
  ring

theorem q_bound (hR : 0 < R) (i : ZMod N) :
    ‖diff (A).q i (X)‖ ≤ 4/R*(‖X‖ / spacing N) := by
  apply diff_bound hR
  intro j
  exact VolumeTrial.diagonal_bound (U := readQ δ j) (by positivity)
    (fun _ hx => (support hR hx j).1.le)

theorem psi_bound (hR : 0 < R) (i : ZMod N) :
    ‖diff (A).ψ i (X)‖ ≤ 4/R*(‖X‖ / spacing N) := by
  apply diff_bound hR
  intro j
  exact VolumeTrial.diagonal_bound (U := readPsi η j) (by positivity)
    (fun _ hx => (support hR hx j).2.le)

theorem up_psi_bound (hR : 1 ≤ R) (i : ZMod N) :
    ‖(A).up i (diff (A).ψ i (X))‖ ≤ Real.exp 2 * (4/R*(‖X‖ / spacing N)) := by
  have hr := zero_lt_one.trans_le hR
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (psi_bound (m:=m) (δ:=δ) (η:=η) hbar hr i) (Real.exp_pos _).le)
  apply VolumeTrial.diagonal_bound (U := fun c => Real.exp (readQ δ i c)) (Real.exp_pos _).le
  intro c hc
  rw [abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  have hx : (X) c ≠ 0 := by
    intro hh
    apply hc
    rw [diff,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
      PiLp.smul_apply,PiLp.sub_apply,ψ_apply,ψ_apply,hh,mul_zero,mul_zero,sub_zero,smul_zero]
  exact (le_abs_self _).trans ((support hr hx i).1.le.trans (div_le_self (by norm_num) hR))

#print axioms q_bound
#print axioms psi_bound
#print axioms up_psi_bound
end ADM.Gowdy.VolumeNarrow
