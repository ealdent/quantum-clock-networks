import TorusNoetherSpin

/-! # Vanishing of the limiting translation derivative -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Noether
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open LatticeCharge (Site Data idx angular)
open LatticeAtlas (Sequence coefficient site envelope loss lighter envelope_pos)
open TensorForm (Index)
open TorusMetric
variable {s c : ℝ} {u : Atlas s c} {d v : State} {S : Finset Site}
  {γ : ℝ → State} {τ : ℝ}

theorem derivative_weak (hd : Ball s u.t d) :
    fderiv ℝ u.H d = (fderiv ℝ u.hw (weaken d)).comp weaken := by
  change fderiv ℝ (u.hw ∘ weaken) d = _
  rw [fderiv_comp d (u.analytic_hw hd.relaxed).differentiableAt weaken.differentiableAt,
    weaken.fderiv]

theorem torque_limit (hd : Ball s u.t d) (j : I) :
    Tendsto (fun S => fderiv ℝ u.H d (turn S j d)) atTop (𝓝 0) := by
  have ht : Tendsto (fun S => weaken (cutoff S d)) atTop (𝓝 (weaken d)) :=
    ((show Continuous (fun D : State →L[ℝ] State => D d) from
      continuous_id.clm_apply continuous_const).tendsto _).comp operator_limit
  have hf : ContinuousAt (fderiv ℝ u.hw) (weaken d) :=
    (u.analytic_hw hd.relaxed).fderiv.continuousAt
  let D := fun S => fderiv ℝ u.hw (weaken d) - fderiv ℝ u.hw (weaken (cutoff S d))
  have hD : Tendsto (fun S => ‖D S‖) atTop (𝓝 0) := by
    have hh := (tendsto_iff_norm_sub_tendsto_zero
      (f := fun S => fderiv ℝ u.hw (weaken (cutoff S d))) (a := atTop)).mp
      (hf.tendsto.comp ht)
    simp only [D,norm_sub_rev (fderiv ℝ u.hw (weaken d))]
    exact hh
  apply squeeze_zero_norm (a := fun S => ‖D S‖ * ‖d‖)
  · intro S
    have eq : fderiv ℝ u.H d (turn S j d) = D S (weaken (turn S j d)) := by
      have h := finite_zero hd S j
      rw [derivative_weak (hd.truncate S),ContinuousLinearMap.comp_apply] at h
      rw [derivative_weak hd,ContinuousLinearMap.comp_apply]
      simp only [D,ContinuousLinearMap.sub_apply,h,sub_zero]
    rw [eq]
    exact ((D S).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (turn_bound S j d) (norm_nonneg _))
  · simpa only [zero_mul] using hD.mul_const ‖d‖

#print axioms torque_limit

end ADM.Quantum.TorusAtlas.Noether
