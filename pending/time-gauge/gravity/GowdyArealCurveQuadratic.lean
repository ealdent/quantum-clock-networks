import GowdyArealCharge

/-! # Exact quadratic curves on the Gowdy momentum level

The second-order correction can itself be chosen null and orthogonal to the
desired velocity. This gives a curve for every real parameter.
-/
noncomputable section
namespace ADM.Gowdy.ArealCurve
open Cauchy Real Filter Set ArealCharge
open scoped ContDiff Topology ENat
set_option maxHeartbeats 780000
set_option maxRecDepth 2400

variable {d v e : Data}

theorem polar_flip (d e : Data) : Data.polar d e = Data.polar e d := by
  unfold Data.polar
  refine intervalIntegral.integral_congr fun _ _ => ?_
  ring

theorem polar_self (d : Data) : Data.polar d d = 2 * d.momentum := by
  have hh : line d d (-1) = zero := by
    apply Data.ext <;> intro x <;> simp [line, zero]
  have hm := momentum_line d d (-1)
  rw [hh, show zero.momentum = 0 by simp [Data.momentum, zero]] at hm
  linarith only [hm]

theorem polar_line_right (hd : Smooth d) (hv : Smooth v) (he : Smooth e) (t : ℝ) :
    Data.polar d (line v e t) = Data.polar d v + t * Data.polar d e := by
  rw [← generator_pair hd (hv.affine he t).circle, omega_line_right,
    generator_pair hd hv.circle, generator_pair hd he.circle]

theorem polar_scale_right (hd : Smooth d) (hv : Smooth v) (t : ℝ) :
    Data.polar d (scale t v) = t * Data.polar d v := by
  rw [← generator_pair hd (hv.scaled t).circle, omega_flip, omega_scale, omega_flip v,
    generator_pair hd hv.circle]
  ring

/-- A nonstationary background admits a smooth datum with any prescribed pairing. -/
theorem prescribe (hd : Smooth d) (hg : generator d hd ≠ zero) (r : ℝ) :
    ∃ w : Data, Smooth w ∧ Data.polar d w = r := by
  have he : ∃ e : Data, Smooth e ∧ Data.polar d e ≠ 0 := by
    by_contra! h
    exact hg (nondegenerate (smooth_generator hd) fun w hw => by
      rw [generator_pair hd hw.circle, h w hw])
  obtain ⟨w, hw, hp⟩ := he
  refine ⟨scale (r / Data.polar d w) w, hw.scaled _, ?_⟩
  rw [polar_scale_right hd hw, div_mul_cancel₀ _ hp]

/-- Adding multiples of the velocity and the background removes the cubic
and quartic coefficients without changing the quadratic coefficient. -/
theorem null_correction (hd : Smooth d) (hz : d.momentum = 0)
    (hg : generator d hd ≠ zero) (hv : Tangent d v) :
    ∃ a : Data, Smooth a ∧ Data.polar d a = -v.momentum ∧
      Data.polar v a = 0 ∧ a.momentum = 0 := by
  obtain ⟨hs, hp⟩ := tangent_polar.mp hv
  by_cases hm : v.momentum = 0
  · refine ⟨zero, smooth_zero, ?_⟩
    rw [hm]
    simp [Data.polar, Data.momentum, zero]
  obtain ⟨e, he, hde⟩ := prescribe hd hg (-v.momentum)
  let t := -Data.polar v e / (2 * v.momentum)
  let w := line e v t
  have hw : Smooth w := he.affine hs t
  have hdw : Data.polar d w = -v.momentum := by
    rw [polar_line_right hd he hs, hde, hp, mul_zero, add_zero]
  have hvw : Data.polar v w = 0 := by
    rw [polar_line_right hs he hs, polar_self]
    unfold t
    rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hm), add_neg_cancel]
  let b := -w.momentum / (-v.momentum)
  refine ⟨line w d b, hw.affine hd b, ?_, ?_, ?_⟩
  · rw [polar_line_right hd hw hd, hdw, polar_self, hz]
    ring
  · rw [polar_line_right hs hw hd, hvw, polar_flip v d, hp]
    ring
  rw [momentum_line, polar_flip w d, hdw, hz]
  unfold b
  rw [div_mul_cancel₀ _ (neg_ne_zero.mpr hm), add_neg_cancel]
  ring

theorem regular_quadratic (hd : Smooth d) (hz : d.momentum = 0)
    (hg : generator d hd ≠ zero) (hv : Tangent d v) :
    ∃ a : Data, Smooth a ∧ ∀ t : ℝ, (line d (line v a t) t).momentum = 0 := by
  obtain ⟨a, ha, hda, hva, hma⟩ := null_correction hd hz hg hv
  refine ⟨a, ha, fun t => ?_⟩
  rw [momentum_line, polar_line_right hd hv.1 ha, momentum_line,
    hz, (tangent_polar.mp hv).2, hda, hva, hma]
  ring

#print axioms polar_flip
#print axioms polar_self
#print axioms polar_line_right
#print axioms polar_scale_right
#print axioms prescribe
#print axioms null_correction
#print axioms regular_quadratic

end ADM.Gowdy.ArealCurve
