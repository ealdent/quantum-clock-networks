import SliceHardyLocalizeCost

/-! # Positive-energy time localization at inverse-resolution cost -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Gowdy.Weyl GroupLaw
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {α δ : ℝ}

/-- A deterministic frequency band and an explicit energy cap for every
resolution. The norm approximation holds along the entire orbit. -/
theorem localize_frequency (hα : 0 < α) (hδ : 0 < δ) :
    ∃ x : ↥(GroupLaw.domain flow), ‖x.val‖ = 1 ∧
      (⟪x.val,energy flow x⟫_ℂ).re ∈ Ioo (1/δ) (localBand α/δ) ∧
      ‖energy flow x‖ ≤ localBand α/δ ∧
      (∀ t : ℝ, Shift.Supported (Icc (1/δ) (localBand α/δ))
        (fourier (embed (flow t x.val)))) ∧
      ∀ t : ℝ, ∃ ξ : H, ‖ξ‖ = 1 ∧ Shift.Supported (Icc (t-δ) (t+δ)) ξ ∧
        ‖embed (flow t x.val) - ξ‖ ≤ α := by
  obtain ⟨x,ξ,hx,hξ,he,hb,h⟩ := localize_band hα hδ
  exact ⟨x,hx,he,hb,fun t => (h t).1,
    fun t => ⟨Shift.U t ξ,((Shift.U t).norm_map ξ).trans hξ,(h t).2.1,(h t).2.2.le⟩⟩

theorem localize (hα : 0 < α) :
    ∃ B : ℝ, 0 < B ∧ ∀ δ : ℝ, 0 < δ → ∃ x : ↥(GroupLaw.domain flow), ‖x.val‖ = 1 ∧
      (⟪x.val,energy flow x⟫_ℂ).re ≤ B/δ ∧ ‖energy flow x‖ ≤ B/δ ∧
      ∀ t : ℝ, ∃ ξ : Shift.H, ‖ξ‖ = 1 ∧ Shift.Supported (Icc (t-δ) (t+δ)) ξ ∧
        ‖embed (flow t x.val) - ξ‖ ≤ α := by
  refine ⟨localBand α,localBand_pos hα,fun δ hδ => ?_⟩
  obtain ⟨x,hx,he,hb,_,h⟩ := localize_frequency hα hδ
  exact ⟨x,hx,he.2.le,hb,h⟩

theorem leakage {x ζ : H} {K : Set ℝ} (hK : MeasurableSet K) (hs : Shift.Supported K ζ)
    (he : ‖x-ζ‖ ≤ α) : (∫ r in Kᶜ, ‖x r‖^2) ≤ α^2 := by
  have mass (f : H) : Integrable (fun r => ‖f r‖^2) volume ∧
      (∫ r, ‖f r‖^2) = ‖f‖^2 := by
    have hi := L2.integrable_inner (𝕜 := ℂ) f f
    have hh : (fun r => ‖f r‖^2) = fun r => RCLike.re ⟪f r,f r⟫_ℂ :=
      funext fun r => (inner_self_eq_norm_sq (𝕜 := ℂ) (f r)).symm
    rw [hh]
    refine ⟨hi.re,?_⟩
    rw [integral_re hi,← L2.inner_def,inner_self_eq_norm_sq]
  have h : (∫ r in Kᶜ, ‖x r‖^2) = ∫ r in Kᶜ, ‖(x-ζ) r‖^2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hs,ae_restrict_of_ae (Lp.coeFn_sub x ζ),
      ae_restrict_mem (μ := volume) (s := Kᶜ) hK.compl]
      with r hr h hz
    rw [h,Pi.sub_apply,hr hz,sub_zero]
  rw [h]
  refine (setIntegral_le_integral (mass (x-ζ)).1
    (ae_of_all _ (fun r => sq_nonneg _))).trans ?_
  rw [(mass (x-ζ)).2]
  exact pow_le_pow_left₀ (norm_nonneg _) he 2

theorem localize_mass (hα : 0 < α) (hδ : 0 < δ) :
    ∃ x : ↥(GroupLaw.domain flow), ‖x.val‖ = 1 ∧
      (⟪x.val,energy flow x⟫_ℂ).re ≤ localBand α/δ ∧ ‖energy flow x‖ ≤ localBand α/δ ∧
      ∀ t : ℝ, (∫ r in (Icc (t-δ) (t+δ))ᶜ, ‖embed (flow t x.val) r‖^2) ≤ α^2 := by
  obtain ⟨x,hx,he,hb,_,h⟩ := localize_frequency hα hδ
  refine ⟨x,hx,he.2.le,hb,fun t => ?_⟩
  obtain ⟨ξ,_,hs,ht⟩ := h t
  exact leakage measurableSet_Icc hs ht

theorem localize_bound (x : ↥(GroupLaw.domain flow)) (hδ : 0 < δ)
    (h : ∀ t : ℝ, ∃ ξ : Shift.H, ‖ξ‖ = 1 ∧ Shift.Supported (Icc (t-δ) (t+δ)) ξ ∧
      ‖embed (flow t x.val) - ξ‖ ≤ α) :
    (max 0 (Real.sqrt 2-2*α))^2 / 4 ≤ δ * (⟪x.val,energy flow x⟫_ℂ).re := by
  rw [(mean_energy x).2]
  exact localization_cost (mean_energy x).1 hδ h

#print axioms localize_frequency
#print axioms localize
#print axioms leakage
#print axioms localize_mass
#print axioms localize_bound

end ADM.Slice.Hardy
