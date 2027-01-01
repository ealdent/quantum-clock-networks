import ClockFlow.Strip

/-! A jointly continuous family on a compact parameter interval
is holomorphic as a function with values in the continuous functions
if it is so at each parameter. Use Cauchy on evaluation maps. -/
noncomputable section
namespace ClockFlow.Tube
open Complex Filter Topology Set MeasureTheory Metric
variable {s : Set ℂ} {z w d : ℂ} {a b h x y : ℝ}

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

theorem family (o : IsOpen s) (F : ℂ → C(K,ℂ)) (fc : ContinuousOn F s)
    (p : ∀ x, DifferentiableOn ℂ (fun z => F z x) s) :
    AnalyticOnNhd ℂ F s := by
  intro c hc
  obtain ⟨r,hr,k⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hc)
  let R : NNReal := ⟨r,hr.le⟩
  have t : ContinuousOn F (sphere c r) := fc.mono (sphere_subset_closedBall.trans k)
  have g := hasFPowerSeriesOn_cauchy_integral (R := R) (t.circleIntegrable hr.le)
    (show 0 < R from hr)
  apply g.analyticAt.congr
  filter_upwards [ball_mem_nhds c hr] with v hv
  ext x
  let L := ContinuousMap.evalCLM ℂ (M := ℂ) x
  have i : CircleIntegrable (fun z => (z-v)⁻¹ • F z) c r := by
    apply ContinuousOn.circleIntegrable hr.le
    apply ContinuousOn.smul _ t
    apply (continuousOn_id.sub continuousOn_const).inv₀
    intro z hz h
    obtain rfl := sub_eq_zero.mp h
    exact (mem_ball.mp hv).ne (mem_sphere.mp hz)
  have f := ((p x).mono (closure_ball_subset_closedBall.trans k)).diffContOnCl
  have j := f.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hv
  change L ((2*↑Real.pi*I)⁻¹ • circleIntegral (fun z => (z-v)⁻¹ • F z) c r) = _
  rw [map_smul,circleIntegral,← L.intervalIntegral_comp_comm i.out]
  simpa only [map_smul,ContinuousMap.evalCLM_apply,circleIntegral] using j

end ClockFlow.Tube
