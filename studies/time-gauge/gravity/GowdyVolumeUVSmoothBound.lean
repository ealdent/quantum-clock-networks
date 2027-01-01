import GowdyVolumeUVSmoothBoundBase

/-! # Uniform quadratic overlap bound after the momentum shear

On a bounded signed-momentum set the off-diagonal rate decays as
one over the mode number. With a vacuum input the overlap error is
quadratic both in this rate and in the elapsed log area.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

theorem smoothSite_overlap {k : ℝ} (hk : k ≠ 0) (a b : ℝ) (n : ℕ) :
    ⟪ket 0,smoothSite k a b n (ket 0)⟫_ℂ =
      (spin (omega k n) a b vacLabel.val).1⁻¹ := by
  change coordinate 0 (smoothSite k a b n (ket 0)) = _
  rw [coordinate_apply,← ray_vacLabel,smoothSite_ray hk,squeezed_zero (spin_det _ _ _ _)]

private def boundRate (A K : ℝ) := |K| * (Real.exp (1-A) / (8*Real.pi)) / 4

private theorem rate_on_interval (A : ℝ) {K k h : ℝ} (hK : |k| ≤ K)
    (hh : |h| ≤ 1) (n : ℕ) (t : ℝ) (ht : t ∈ uIcc A (A+h)) :
    |shearRate (omega k n) t| / 4 ≤ boundRate A K / ((n:ℝ)+1) := by
  have ht' := abs_sub_left_of_mem_uIcc ht
  rw [add_sub_cancel_left] at ht'
  have he : -t ≤ 1 - A := by linarith only [(abs_le.mp (ht'.trans hh)).1]
  have hk := hK.trans (le_abs_self K)
  have hd : 0 < 8*Real.pi*((n:ℝ)+1) := by positivity
  rw [shearRate_omega,abs_mul,abs_div,abs_of_pos (Real.exp_pos _),abs_of_pos hd]
  calc
    _ ≤ |K| * (Real.exp (1-A) / (8*Real.pi*((n:ℝ)+1))) / 4 := by gcongr
    _ = _ := by unfold boundRate; rw [← div_div]; ring

theorem smoothSite_bound (A K : ℝ) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ {k h : ℝ}, k ≠ 0 → |k| ≤ K → |h| ≤ ε → ∀ n : ℕ,
      ‖⟪ket 0,smoothSite k A (A+h) n (ket 0)⟫_ℂ - 1‖ ≤
        C / ((n:ℝ)+1)^2 * |h|^2 := by
  let D := boundRate A K
  have hD : 0 ≤ D := by unfold D boundRate; positivity
  refine ⟨4*D^2,min 1 ((1/2)/(D+1)),by positivity,by positivity,?_⟩
  intro k h hk hK hh n
  have h₁ := hh.trans (min_le_left _ _)
  have h₂ := (le_div_iff₀ (by positivity : 0 < D+1)).mp (hh.trans (min_le_right _ _))
  have hs : D / ((n:ℝ)+1) * |A+h-A| ≤ 1/2 := by
    rw [add_sub_cancel_left]
    refine (mul_le_mul_of_nonneg_right (div_le_self hD (by simp : 1 ≤ (n:ℝ)+1))
      (abs_nonneg h)).trans ?_
    linarith only [h₂,abs_nonneg h]
  have he := (spin_evolves (omega_ne hk n) A vacLabel.val).short_bound
    (fun t => spin_det (omega k n) A t vacLabel)
    (a := A) (by rw [spin_self]; rfl) (by positivity) hs (rate_on_interval A hK h₁ n)
  rw [smoothSite_overlap hk]
  refine he.2.trans_eq ?_
  rw [add_sub_cancel_left,mul_pow,div_pow]
  ring

#print axioms smoothSite_overlap
#print axioms smoothSite_bound

end ADM.Gowdy.VolumeUV
