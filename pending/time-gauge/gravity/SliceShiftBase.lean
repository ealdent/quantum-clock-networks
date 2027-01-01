import GowdyHistoryShift

/-! # Translation of real-line states and localization -/
noncomputable section
namespace ADM.Slice.Shift
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace
set_option maxHeartbeats 800000

abbrev H := Lp ℂ 2 (volume : Measure ℝ)

def U (t : ℝ) : H ≃ₗᵢ[ℂ] H := ADM.Gowdy.History.shift t

def unitary (t : ℝ) : H →L[ℂ] H := (U t).toLinearIsometry.toContinuousLinearMap

@[simp] theorem unitary_apply (t : ℝ) (ψ : H) : unitary t ψ = U t ψ := rfl

theorem U_ae (t : ℝ) (ψ : H) :
    ⇑(U t ψ) =ᵐ[volume] fun r => ψ (r - t) := ADM.Gowdy.History.shift_ae t ψ

@[simp] theorem U_zero (ψ : H) : U 0 ψ = ψ := ADM.Gowdy.History.shift_zero ψ

theorem U_add (s t : ℝ) (ψ : H) :
    U (s + t) ψ = U s (U t ψ) := ADM.Gowdy.History.shift_add s t ψ

theorem U_joint : Continuous (fun p : ℝ × H => U p.1 p.2) :=
  ADM.Gowdy.History.shift_joint

theorem U_strong (ψ : H) : Continuous (fun t => U t ψ) :=
  U_joint.comp (continuous_id.prodMk continuous_const)

@[simp] theorem unitary_zero : unitary 0 = 1 :=
  ContinuousLinearMap.ext U_zero

theorem unitary_add (s t : ℝ) : unitary (s + t) = unitary s * unitary t :=
  ContinuousLinearMap.ext (U_add s t)

@[simp] theorem unitary_adjoint (t : ℝ) :
    ContinuousLinearMap.adjoint (unitary t) = unitary (-t) := by
  refine ContinuousLinearMap.ext fun ψ => ext_inner_left ℂ fun φ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, unitary_apply, unitary_apply]
  exact (U t).inner_map_eq_flip φ ψ

/-- The support condition is imposed on an equivalence class modulo null sets. -/
def Supported (K : Set ℝ) (ψ : H) : Prop := ∀ᵐ r ∂volume, r ∉ K → ψ r = 0

def pulse (a b : ℝ) : H :=
  indicatorConstLp 2 (s := Icc a b) measurableSet_Icc
    (by rw [Real.volume_Icc]; finiteness) (1 : ℂ)

theorem pulse_ae (a b : ℝ) :
    ⇑(pulse a b) =ᵐ[volume] (Icc a b).indicator (fun _ => (1 : ℂ)) :=
  indicatorConstLp_coeFn

theorem pulse_supported (a b : ℝ) : Supported (Icc a b) (pulse a b) := by
  filter_upwards [pulse_ae a b] with x hx hn
  rw [hx, indicator_of_notMem hn]

theorem pulse_norm {a b : ℝ} (h : a ≤ b) : ‖pulse a b‖ = Real.sqrt (b-a) := by
  rw [pulse, norm_indicatorConstLp (by norm_num) (by norm_num), measureReal_def,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr h), ENNReal.toReal_ofNat,
    ← Real.sqrt_eq_rpow, norm_one, one_mul]

theorem exists_localized {a b : ℝ} (hab : a < b) :
    ∃ ψ : H, ‖ψ‖ = 1 ∧ Supported (Icc a b) ψ := by
  let ψ := pulse a b
  have hn : 0 < ‖ψ‖ := by
    rw [show ψ = pulse a b from rfl, pulse_norm hab.le]
    exact Real.sqrt_pos.2 (sub_pos.2 hab)
  refine ⟨(‖ψ‖ : ℂ)⁻¹ • ψ, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn,
      inv_mul_cancel₀ hn.ne']
  · filter_upwards [Lp.coeFn_smul (‖ψ‖ : ℂ)⁻¹ ψ, pulse_supported a b] with x hx hp h
    rw [hx, Pi.smul_apply, show ψ x = 0 from hp h, smul_zero]

theorem orthogonal_of_local {t : ℝ} (ht : t ≠ 0) {ψ : H}
    (hψ : Supported (Icc 0 (|t|/2)) ψ) : ⟪U t ψ, ψ⟫_ℂ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [U_ae t ψ, hψ, (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae hψ]
    with r hU h hr
  rw [hU]
  by_cases hmem : r ∈ Icc 0 (|t|/2)
  · have hn : r - t ∉ Icc 0 (|t|/2) := by
      intro hx
      rcases hmem with ⟨ha,hb⟩
      rcases hx with ⟨hc,hd⟩
      rcases ht.lt_or_gt with ht|ht
      · rw [abs_of_neg ht] at hd
        linarith
      · rw [abs_of_pos ht] at hb
        linarith
    rw [hr hn, inner_zero_left]
    rfl
  · rw [h hmem, inner_zero_right]
    rfl

/-- Every nonzero relative shift separates some unit vector from its translate.
The vector can depend on the time difference. -/
theorem unitary_separation {s t : ℝ} (hst : s ≠ t) :
    Real.sqrt 2 ≤ ‖unitary s - unitary t‖ := by
  obtain ⟨ψ,hψ,hs⟩ := exists_localized (half_pos (abs_pos.mpr (sub_ne_zero.mpr hst)))
  have horth : ⟪U s ψ, U t ψ⟫_ℂ = 0 := by
    have h : U s ψ = U t (U (s-t) ψ) := by rw [← U_add, add_sub_cancel]
    rw [h, LinearIsometryEquiv.inner_map_map]
    exact orthogonal_of_local (sub_ne_zero.mpr hst) hs
  have he : ‖(unitary s - unitary t) ψ‖ ^ 2 = 2 := by
    rw [ContinuousLinearMap.sub_apply, unitary_apply, unitary_apply, norm_sub_sq (𝕜 := ℂ),
      horth, map_zero, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hψ]
    norm_num
  have hu := (unitary s - unitary t).le_opNorm ψ
  rw [hψ, mul_one] at hu
  exact (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, he.ge.trans (pow_le_pow_left₀ (norm_nonneg _) hu 2)⟩)

theorem unitary_discontinuous_at (t : ℝ) : ¬ ContinuousAt unitary t := by
  intro hc
  have he : ∀ᶠ s in 𝓝[≠] t, dist (unitary s) (unitary t) < Real.sqrt 2 :=
    eventually_nhdsWithin_of_eventually_nhds
      (hc (Metric.ball_mem_nhds (unitary t) (by positivity : 0 < Real.sqrt 2)))
  obtain ⟨s, hs, hn⟩ := (he.and eventually_mem_nhdsWithin).exists
  rw [dist_eq_norm] at hs
  exact (unitary_separation (s := s) (t := t) hn).not_gt hs

theorem unitary_discontinuous : ¬ ContinuousAt unitary 0 := unitary_discontinuous_at 0

#print axioms U_joint
#print axioms unitary_separation
#print axioms unitary_discontinuous_at

end ADM.Slice.Shift
