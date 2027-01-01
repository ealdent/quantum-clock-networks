import GowdyArealCurveContinuity

/-! # Velocities of zero-charge curves on the periodic Cauchy data

The curve is written as d + t h(t). The secant extends to its velocity at
zero. Joint continuity is required only along the initial slice.
-/
noncomputable section
namespace ADM.Gowdy.ArealCurve
open Cauchy Real Filter Set ArealCharge
open scoped ContDiff Topology ENat
set_option maxHeartbeats 780000
set_option maxRecDepth 2400

variable {d v e : Data}

variable {h : ℝ → Data}

structure Secant (v : Data) (h : ℝ → Data) : Prop where
  initial : h 0 = v
  smooth : ∀ᶠ t in 𝓝 0, Smooth (h t)
  g : ∀ x, ContinuousAt (fun z : ℝ × ℝ => (h z.1).g z.2) (0,x)
  p : ∀ x, ContinuousAt (fun z : ℝ × ℝ => (h z.1).p z.2) (0,x)
  gx : ∀ x, ContinuousAt (fun z : ℝ × ℝ => deriv (h z.1).g z.2) (0,x)

def Realizable (d v : Data) : Prop :=
  ∃ h : ℝ → Data, Secant v h ∧ ∀ᶠ t in 𝓝 0, (line d (h t) t).momentum = 0

theorem line_at_zero (d v : Data) : line d v 0 = d := by
  apply Data.ext <;> intro x <;> simp [line]

theorem deriv_g_line (d v : Data) (t x : ℝ) :
    deriv (line d v t).g x = deriv d.g x + t * deriv v.g x :=
  ((d.g2.differentiable (by norm_num) x).hasDerivAt.add
    ((v.g2.differentiable (by norm_num) x).hasDerivAt.const_mul t)).deriv

theorem secant_line (hv : Smooth v) (he : Smooth e) : Secant v (line v e) := by
  refine ⟨line_at_zero v e, Eventually.of_forall (hv.affine he), ?_, ?_, ?_⟩
  · exact fun _ => ((v.g2.continuous.comp continuous_snd).add
      (continuous_fst.mul (e.g2.continuous.comp continuous_snd))).continuousAt
  · exact fun _ => ((v.p1.continuous.comp continuous_snd).add
      (continuous_fst.mul (e.p1.continuous.comp continuous_snd))).continuousAt
  simp_rw [deriv_g_line]
  exact fun _ => (((v.g2.continuous_deriv (by norm_num)).comp continuous_snd).add
    (continuous_fst.mul ((e.g2.continuous_deriv (by norm_num)).comp continuous_snd))).continuousAt

theorem Secant.smooth_initial (H : Secant v h) : Smooth v :=
  H.initial ▸ H.smooth.self_of_nhds

theorem Secant.smooth_curve (H : Secant v h) (hd : Smooth d) :
    ∀ᶠ t in 𝓝 0, Smooth (line d (h t) t) :=
  H.smooth.mono fun t ht => hd.affine ht t

private theorem affine_velocity (c : ℝ) (f : ℝ → ℝ) (hf : ContinuousAt f 0) :
    HasDerivAt (fun t => c + t * f t) (f 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hf.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  rw [slope_def_field]
  simp only [zero_mul, add_zero, add_sub_cancel_left, sub_zero, mul_div_cancel_left₀ _ ht]

theorem Secant.deriv (H : Secant v h) (d : Data) (x : ℝ) :
    HasDerivAt (fun t => (line d (h t) t).g x) (v.g x) 0 ∧
    HasDerivAt (fun t => (line d (h t) t).p x) (v.p x) 0 := by
  rw [← H.initial]
  exact ⟨affine_velocity (d.g x) (fun t => (h t).g x)
      ((H.g x).comp_of_eq (continuousAt_id.prodMk (continuousAt_const (y := x))) rfl),
    affine_velocity (d.p x) (fun t => (h t).p x)
      ((H.p x).comp_of_eq (continuousAt_id.prodMk (continuousAt_const (y := x))) rfl)⟩

theorem Secant.charge_deriv (H : Secant v h) (d : Data) :
    HasDerivAt (fun t => (line d (h t) t).momentum) (Data.polar d v) 0 := by
  have hc : ContinuousAt (fun t => Data.polar d (h t) + t * (h t).momentum) 0 :=
    (polar_continuousAt d H.p H.gx).add
      (continuousAt_id.mul (momentum_continuousAt H.p H.gx))
  have hd := affine_velocity d.momentum _ hc
  simp only [H.initial, zero_mul, add_zero] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun t => by
    simp only [momentum_line]
    ring)

theorem Realizable.tangent (H : Realizable d v) : Tangent d v := by
  obtain ⟨h, hh, hz⟩ := H
  refine tangent_polar.mpr ⟨hh.smooth_initial, (hh.charge_deriv d).unique ?_⟩
  exact (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hz

/-- At a stationary point every nearby smooth secant has zero linear term.
The exact quadratic remainder therefore forces zero momentum in the limit. -/
theorem Realizable.stationary_zero (H : Realizable d v) (hd : Smooth d)
    (hz : d.momentum = 0) (hg : generator d hd = zero) : v.momentum = 0 := by
  obtain ⟨h, hh, hc⟩ := H
  have hm := (momentum_continuousAt hh.p hh.gx).tendsto
  rw [hh.initial] at hm
  refine tendsto_nhds_unique_of_eventuallyEq
    (hm.mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))) tendsto_const_nhds ?_
  filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hh.smooth,
    eventually_nhdsWithin_of_eventually_nhds hc] with t ht hs hc'
  exact (zero_level_line_iff hz ((stationary hd hg (h t)).1.mpr hs) (show t ≠ 0 from ht)).mp hc'

#print axioms Secant
#print axioms Realizable
#print axioms line_at_zero
#print axioms deriv_g_line
#print axioms secant_line
#print axioms Secant.smooth_initial
#print axioms Secant.smooth_curve
#print axioms Secant.deriv
#print axioms Secant.charge_deriv
#print axioms Realizable.tangent
#print axioms Realizable.stationary_zero

end ADM.Gowdy.ArealCurve
