import SliceGaussConfidence

/-! # Rate loss from probability outside the central patch -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Gowdy.Weyl GroupLaw
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {T η : ℝ}

private theorem weighted_lower (x : H) (hx : ‖x‖ = 1) {K : Set ℝ} (hK : MeasurableSet K)
    (f : ℝ → ℝ) (A : Pair.Op H)
    (he : ⇑(A x) =ᵐ[volume] fun r => (f r:ℂ) * x r)
    {L B : ℝ} (hi : ∀ r ∈ K, L ≤ f r) (ho : ∀ r, L - B ≤ f r) :
    L - B * (∫ r in Kᶜ, ‖x r‖^2) ≤ (⟪x,A x⟫_ℂ).re := by
  let m := fun r : ℝ => ‖x r‖^2
  have hh := L2.integrable_inner (𝕜 := ℂ) x (A x)
  have hm : Integrable m volume := (Gaussian.mass x).1
  have h : L - B * (∫ r in Kᶜ, ‖x r‖^2) =
      ∫ r : ℝ, L * m r - B * Kᶜ.indicator m r := by
    rw [integral_sub (hm.const_mul L) ((hm.indicator hK.compl).const_mul B),
      integral_const_mul,integral_const_mul,integral_indicator hK.compl]
    unfold m
    rw [(Gaussian.mass x).2,hx,one_pow,mul_one]
  rw [h]
  change _ ≤ RCLike.re ⟪x,A x⟫_ℂ
  rw [L2.inner_def,← integral_re hh]
  apply integral_mono_ae ((hm.const_mul L).sub ((hm.indicator hK.compl).const_mul B)) hh.re
  filter_upwards [he] with r hr
  change L * m r - B * Kᶜ.indicator m r ≤ RCLike.re ⟪x r,A x r⟫_ℂ
  rw [hr,← smul_eq_mul (f r:ℂ) (x r),inner_smul_right]
  have hp : RCLike.re ((f r:ℂ) * ⟪x r,x r⟫_ℂ) = f r * m r := by
    unfold m
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (x r)]
    exact Complex.re_ofReal_mul _ _
  rw [hp]
  by_cases hk : r ∈ K
  · rw [indicator_of_notMem (show r ∉ Kᶜ from not_not.mpr hk),mul_zero,sub_zero]
    exact mul_le_mul_of_nonneg_right (hi r hk) (sq_nonneg _)
  rw [indicator_of_mem (show r ∈ Kᶜ from hk),← sub_mul]
  exact mul_le_mul_of_nonneg_right (ho r) (sq_nonneg _)

/-- Only the miss probability enters. No square-root loss is needed for
a diagonal shear reading. The estimate holds for every launch. -/
theorem tracks_of_leakage {x : Space} (hx : ‖x‖ = 1)
    (h : (1 + rateFactor) * (∫ r in (Icc (-(T/4)) (T/4))ᶜ, ‖embed x r‖^2) ≤ η) :
    Tracks η T x := by
  intro s c a ε p u j γ q r t hr ht hrt
  let v := Quantum.Motion.Readout.speed u a j p
  have hv : 0 < v := Quantum.Motion.Readout.speed_pos (Signal.radius_pos q) q.clock
  let L := v * (t-r)
  have hL : 0 ≤ L := mul_nonneg hv.le (sub_nonneg.mpr hrt)
  let f := fun z => Signal.value u a T γ j (Family.cut T (z+t)) -
    Signal.value u a T γ j (Family.cut T (z+r))
  have hi (z : ℝ) (hz : z ∈ Icc (-(T/4)) (T/4)) : L ≤ f z := by
    have hp (w : ℝ) (hw : |w| ≤ T/4) : |z+w| ≤ T/2 :=
      (abs_add_le z w).trans (by linarith only [abs_le.mpr hz,hw])
    have hh := Signal.value_rate q ((hp r hr).trans (half_le_self q.duration.le))
      ((hp t ht).trans (half_le_self q.duration.le)) (add_le_add_left hrt z)
    unfold f
    rw [Family.cut_eq q.duration (hp t ht),Family.cut_eq q.duration (hp r hr)]
    rwa [add_sub_add_left_eq_sub] at hh
  have ho (z : ℝ) : L - (1+rateFactor)*L ≤ f z := by
    have hh := cut_lipschitz.choose_spec.2 T q.duration (z+r) (z+t)
    rw [add_sub_add_left_eq_sub,abs_of_nonneg (sub_nonneg.mpr hrt)] at hh
    have hb : |f z| ≤ rateFactor * L := (Signal.value_lip q _ _).trans
      ((mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*v by positivity)).trans_eq
        (by unfold rateFactor L v; ring))
    linarith only [(abs_le.mp hb).1]
  let A := Family.shear q t - Family.shear q r
  have he : ⇑(A (embed x)) =ᵐ[volume] fun z => (f z:ℂ) * embed x z := by
    simpa only [A,f,symbol,Complex.ofReal_sub] using shear_sub_ae q r t (embed x)
  have hw := weighted_lower (embed x) ((embed.norm_map x).trans hx) measurableSet_Icc f A he hi ho
  simp only [Family.probability_eq,add_sub_add_left_eq_sub]
  rw [show A = Family.shear q t - Family.shear q r from rfl,ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re] at hw
  refine le_trans ?_ hw
  change (1-η)*v*(t-r) ≤ _
  rw [mul_assoc]
  change (1-η)*L ≤ _
  linarith only [mul_le_mul_of_nonneg_right h hL]

#print axioms tracks_of_leakage
end ADM.Slice.Hardy
