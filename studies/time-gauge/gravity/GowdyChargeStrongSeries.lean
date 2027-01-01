import GowdyChargeJac

/-! # Differentiating the charged column in Hilbert norm

On each smaller disk the terms and their complex derivatives are
summably bounded by a binomial series and polynomial geometric series.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Charged
open Filter Set
open scoped Topology InnerProductSpace
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

private def radial (d : ℕ) (z : ℂ) : Oscillator :=
  ∑' j : ℕ, z^j • coeff d j • ket j

private theorem radial_sum (d : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun j : ℕ => z^j • coeff d j • ket j) := by
  have hc : ‖‖z‖‖ < 1 := by simpa only [norm_norm] using hz
  have hb := (hasSum_choose_mul_geometric_of_norm_lt_one d hc).summable
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hz).add hb) ?_
  intro j
  rw [norm_smul,norm_pow,norm_smul,ket_norm,mul_one,← coeff_norm_sq d j]
  have hm : ‖coeff d j‖ ≤ 1 + ‖coeff d j‖^2 := by
    nlinarith only [sq_nonneg (‖coeff d j‖ - 1),sq_nonneg ‖coeff d j‖]
  rw [mul_comm,← one_add_mul]
  exact mul_le_mul_of_nonneg_right hm (by positivity)

private theorem radial_apply (d : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (j : ℕ) :
    radial d z j = z^j * coeff d j := by
  rw [← coordinate_apply,radial,(coordinate j).map_tsum (radial_sum d hz),tsum_eq_single j]
  · rw [map_smul,map_smul,coordinate_apply,ket_apply,if_pos rfl,smul_eq_mul,smul_eq_mul,mul_one]
  · intro k hk
    rw [map_smul,map_smul,coordinate_apply,ket_apply,if_neg (Ne.symm hk),smul_zero,smul_zero]

private theorem derivative_sum (d : ℕ) {R : ℝ} (hR : 0 < R) (hr : R < 1) :
    Summable (fun j : ℕ => (j:ℝ) * R^(j-1) * ‖coeff d j‖) := by
  have h : ‖R‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_pos hR]
  have hc := (hasSum_choose_mul_geometric_of_norm_lt_one d h).summable
  have hp := summable_pow_mul_geometric_of_norm_lt_one 2 h
  have hs : Summable (fun j : ℕ => (j:ℝ) * ‖coeff d j‖ * R^j) := by
    refine Summable.of_nonneg_of_le (fun j => by positivity) ?_ (hp.add hc)
    intro j
    rw [← coeff_norm_sq d j,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith only [sq_nonneg ((j:ℝ) - ‖coeff d j‖),sq_nonneg (j:ℝ),sq_nonneg ‖coeff d j‖]
  refine (hs.div_const R).congr ?_
  intro j
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.add_sub_cancel,pow_succ,← mul_assoc,mul_div_cancel_right₀ _ hR.ne']
    ring

private theorem radial_deriv (d : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (radial d) (∑' j : ℕ, ((j:ℂ)*z^(j-1)) • coeff d j • ket j) z := by
  obtain ⟨R,hzR,hR⟩ := exists_between hz
  have hr := (norm_nonneg z).trans_lt hzR
  have hmem : z ∈ Metric.ball (0:ℂ) R := by rwa [Metric.mem_ball,dist_zero_right]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (j : ℕ) (w : ℂ) => w^j • coeff d j • ket j)
    (g' := fun (j : ℕ) (w : ℂ) => ((j:ℂ)*w^(j-1)) • coeff d j • ket j)
    (derivative_sum d hr hR) Metric.isOpen_ball (convex_ball 0 R).isPreconnected
    (fun j w _ => (hasDerivAt_pow j w).smul_const (coeff d j • ket j)) ?_
    hmem (radial_sum d hz) hmem
  intro j w hw
  rw [Metric.mem_ball,dist_zero_right] at hw
  rw [norm_smul,norm_mul,norm_pow,norm_smul,ket_norm,mul_one,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw.le _) (by positivity)

private theorem state_radial (d : ℕ) (z : Labels) :
    state d z = (z.val.1⁻¹)^(d+1) • radial d (z.val.2/z.val.1) := by
  ext j
  rw [state_apply,amp,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,radial_apply d (ratio_lt z)]
  ring

/-- A differentiable curve of normalized spinors gives a strongly
differentiable charged oscillator column. -/
theorem state_differentiableAt (d : ℕ) {Z : ℝ → Labels} {b : ℝ}
    (hu : DifferentiableAt ℝ (fun t => (Z t).val.1) b)
    (hv : DifferentiableAt ℝ (fun t => (Z t).val.2) b) :
    DifferentiableAt ℝ (fun t => state d (Z t)) b := by
  have hn : (Z b).val.1 ≠ 0 := by
    apply norm_pos_iff.mp
    nlinarith only [(Z b).property,norm_nonneg (Z b).val.1,sq_nonneg ‖(Z b).val.2‖]
  have hr := (radial_deriv d (ratio_lt (Z b))).scomp b (hv.div hu hn).hasDerivAt
  simp only [state_radial]
  exact ((hu.inv hn).pow (d+1)).smul hr.differentiableAt

#print axioms state_differentiableAt

end ADM.Gowdy.VolumeUV.Charged
