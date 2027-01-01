import SliceLinearLimitCoin

/-! # Exact conditioning of the calibrated reading -/
noncomputable section
namespace ADM.Slice.Accuracy.Limit
open Pair Filter Cone Set
open Sample.Binary (coord cross)
open scoped Topology InnerProductSpace ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {f : Frame} {c : ℝ} {hc : 0 < c} {z : Jet}

variable {D : Device Bool} {h δ : ℝ} {i₀ : Bool} {d : Finset (Test (family f hc))}

theorem action_norm (D : Device Bool) (T : Test (family f hc)) :
    ‖action D.effect (raw T)‖ =
      (1-c⁻¹)^2 * |response T| * ‖D.effect false * D.effect true‖ := by
  rw [action_eq D.total,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_mul,
    abs_of_nonneg (sq_nonneg (1-c⁻¹))]

/-- A bound for every vector of the original physical Hilbert space. -/
theorem accurate_of_bound
    (hb : ∀ T ∈ d, (1-c⁻¹)^2 * |response T| * ‖D.effect false * D.effect true‖ ≤ δ)
    (i₀ : Bool) (h : ℝ) : Accurate d D i₀ h δ := by
  apply Fits.accurate
  rintro _ ⟨T,hT,rfl⟩
  rw [action_norm]
  exact hb T hT

theorem accurate_iff (hh : h ≠ 0) (hδ : 0 ≤ δ) :
    Accurate d D i₀ h δ ↔
    ∀ T ∈ d, (1-c⁻¹)^2 * |response T| * ‖D.effect false * D.effect true‖ ≤ δ := by
  refine ⟨fun e T hT => ?_,fun hb => accurate_of_bound hb i₀ h⟩
  rw [← action_norm]
  exact e.fits hh hδ _ ⟨T,hT,rfl⟩

theorem calibrated_iff (hc : 0 < c) (hz : z ∈ f.dom) (k : Fin 3)
    (hh : h ≠ 0) (hδ : 0 ≤ δ) :
    Accurate {calibrated hc hz k} D i₀ h δ ↔
      (1-c⁻¹)^2 * ‖D.effect false * D.effect true‖ ≤ δ := by
  rw [accurate_iff hh hδ]
  simp only [Finset.mem_singleton,forall_eq,response_calibrated,abs_one,mul_one]

theorem gain_pos (hne : c ≠ 1) : 0 < (1-c⁻¹)^2 :=
  sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm (fun e => hne (inv_eq_one.mp e))))

/-- Exact best constant on any test collection which includes a calibrated
reading and has all original responses bounded by one. -/
theorem best_constant (hne : c ≠ 1) (hz : z ∈ f.dom) {k : Fin 3}
    (hmem : calibrated hc hz k ∈ d) (hb : ∀ T ∈ d, |response T| ≤ 1) (C : ℝ) :
    (∀ (D : Device Bool) (i₀ : Bool) (h δ : ℝ), h ≠ 0 → 0 ≤ δ →
      Accurate d D i₀ h δ → ‖D.effect false * D.effect true‖ ≤ C * δ) ↔
        ((1-c⁻¹)^2)⁻¹ ≤ C := by
  let g := (1-c⁻¹)^2
  have hg : 0 < g := gain_pos hne
  constructor
  · intro b
    have hf : Accurate d fair false 1 (g * (1/4)) := by
      apply accurate_of_bound
      intro T ht
      rw [fair_overlap]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hg.le (hb T ht)) (by norm_num)
    have hh := b fair false 1 (g * (1/4)) one_ne_zero (by positivity) hf
    rw [fair_overlap] at hh
    apply le_of_mul_le_mul_right _ hg
    rw [inv_mul_cancel₀ hg.ne']
    linarith only [hh]
  · intro b D i₀ h δ hh hδ e
    have hv := (accurate_iff hh hδ).mp e _ hmem
    rw [response_calibrated,abs_one,mul_one] at hv
    refine le_trans ?_ (mul_le_mul_of_nonneg_right b hδ)
    exact (le_inv_mul_iff₀ hg).mpr hv

theorem best_single (hc : 0 < c) (hne : c ≠ 1) (hz : z ∈ f.dom) (k : Fin 3) (C : ℝ) :
    (∀ (D : Device Bool) (i₀ : Bool) (h δ : ℝ), h ≠ 0 → 0 ≤ δ →
      Accurate {calibrated hc hz k} D i₀ h δ →
        ‖D.effect false * D.effect true‖ ≤ C * δ) ↔
        ((1-c⁻¹)^2)⁻¹ ≤ C := by
  refine best_constant hne hz (Finset.mem_singleton_self _) ?_ C
  simp only [Finset.mem_singleton,forall_eq,response_calibrated,abs_one,le_refl]

#print axioms action_norm
#print axioms accurate_iff
#print axioms calibrated_iff
#print axioms best_constant
#print axioms best_single
end ADM.Slice.Accuracy.Limit
