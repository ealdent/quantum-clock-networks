import GraphKinematicsSpectrum

/-! # A nonzero mark gives a nonzero asymptotic power budget on every visible ray -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

namespace Marker
variable {z a u : ℕ → ℂ}

/-- Leading spectral law with a remainder allowed to go to zero arbitrarily slowly. -/
theorem signal (ha : Summable a) (hz : ∀ i, ‖z i‖ = 1)
    (hinj : Function.Injective z) (j : ℕ)
    (ht : Tendsto (fun n => u n - atoms a z n) atTop (𝓝 0)) :
    Tendsto (mean (fun n => u n / z j ^ n)) atTop (𝓝 (a j)) := by
  have hd : Tendsto (fun n => (u n - atoms a z n) / z j ^ n) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ (by simpa using ht.norm :
      Tendsto (fun n => ‖u n - atoms a z n‖) atTop (𝓝 0))
    intro n
    simp [hz]
  have h := (extract ha hz hinj j).add hd.cesaro_smul
  rw [add_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [mean]
  rw [←smul_add,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [sub_div,add_sub_cancel]

theorem power (ha : Summable a) (hz : ∀ i, ‖z i‖ = 1)
    (hinj : Function.Injective z) {j : ℕ} (hj : a j ≠ 0)
    (ht : Tendsto (fun n => u n - atoms a z n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, (‖a j‖/2)^2 ≤
      (n:ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖u k‖^2 := by
  have h := signal ha hz hinj j ht
  filter_upwards [h.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hj))),
    eventually_gt_atTop 0] with n he hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh : ‖a j‖/2 ≤ (n:ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖u k‖ := by
    apply le_trans he.le
    rw [mean,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (n:ℝ)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [hz] using (norm_sum_le (Finset.range n) (fun k => u k / z j ^ k))
  apply le_trans (pow_le_pow_left₀ (by positivity) hh 2)
  have hs : (∑ k ∈ Finset.range n, ‖u k‖)^2 ≤ (n:ℝ) * ∑ k ∈ Finset.range n, ‖u k‖^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
      (fun _ => (1:ℝ)) (fun k => ‖u k‖)
  rw [mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
  field_simp
  exact le_rfl

theorem no_rapid (ha : Summable a) (hz : ∀ i, ‖z i‖ = 1)
    (hinj : Function.Injective z) {j : ℕ} (hj : a j ≠ 0)
    (ht : Tendsto (fun n => u n - atoms a z n) atTop (𝓝 0)) :
    ¬ Tendsto u atTop (𝓝 0) := by
  intro he
  have h := (he.norm.pow 2).cesaro
  rw [norm_zero,zero_pow (by decide : 2≠0)] at h
  have hb := power ha hz hinj hj ht
  have he' : (‖a j‖/2)^2 ≤ 0 := by
    apply ge_of_tendsto h
    simpa only [div_eq_inv_mul] using hb
  exact (by positivity : 0 < (‖a j‖/2)^2).not_ge he'

end Marker
#print axioms Marker.power
#print axioms Marker.no_rapid
end ADM.GraphKinematics
