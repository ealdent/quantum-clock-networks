import GowdyArealCurveJoint

/-! # A characterization by ordinary smooth two-field curves

For a smooth time-dependent field, the quotient obtained by subtracting
its initial datum and dividing by time extends as a continuous secant.
Neither continuity of the momentum nor smoothness of the velocity has to
be separately imposed.
-/
noncomputable section
namespace ADM.Gowdy.ArealCurve
open Cauchy Real Filter Set ArealCharge
open scoped ContDiff Topology ENat
set_option maxHeartbeats 780000
set_option maxRecDepth 2400

variable {d v e : Data}

variable {γ : ℝ → Data}

/-- A jointly smooth path with prescribed field velocities. Periodicity and
the zero charge constraint are only required near the initial slice. -/
def SmoothVelocity (d v : Data) : Prop :=
  ∃ γ : ℝ → Data, γ 0 = d ∧
    (∀ᶠ t in 𝓝 0, (γ t).Circle ∧ (γ t).momentum = 0) ∧
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => (γ z.1).g z.2) ∧
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => (γ z.1).p z.2) ∧
    ∀ x, HasDerivAt (fun t => (γ t).g x) (v.g x) 0 ∧
      HasDerivAt (fun t => (γ t).p x) (v.p x) 0

def quotient (γ : ℝ → Data) (v : Data) (t : ℝ) : Data :=
  if t = 0 then v else scale t⁻¹ (line (γ t) (γ 0) (-1))

theorem quotient_line (γ : ℝ → Data) (v : Data) (t : ℝ) :
    line (γ 0) (quotient γ v t) t = γ t := by
  by_cases ht : t = 0
  · subst t
    exact line_at_zero _ _
  apply Data.ext <;> intro x <;> simp only [quotient, if_neg ht, line, scale,
    ← mul_assoc, mul_inv_cancel₀ ht] <;> ring

private theorem deriv_scale (d : Data) (t x : ℝ) :
    deriv (scale t d).g x = t * deriv d.g x :=
  ((d.g2.differentiable (by norm_num) x).hasDerivAt.const_mul t).deriv

theorem secant_of_smooth
    (hc : ∀ᶠ t in 𝓝 0, (γ t).Circle)
    (hg : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (γ z.1).g z.2))
    (hp : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (γ z.1).p z.2))
    (hv : ∀ x, HasDerivAt (fun t => (γ t).g x) (v.g x) 0 ∧
      HasDerivAt (fun t => (γ t).p x) (v.p x) 0) : Secant v (quotient γ v) := by
  have h0 : quotient γ v 0 = v := if_pos rfl
  have hs : ∀ᶠ t in 𝓝 0, Smooth (γ t) :=
    hc.mono fun _ h => ⟨h, hg.comp (contDiff_const.prodMk contDiff_id),
      hp.comp (contDiff_const.prodMk contDiff_id)⟩
  have hvc : v.Circle := by
    constructor
    · intro x
      exact (hv _).1.unique ((hv x).1.congr_of_eventuallyEq (hc.mono fun _ h => h.1 x))
    intro x
    exact (hv _).2.unique ((hv x).2.congr_of_eventuallyEq (hc.mono fun _ h => h.2 x))
  have hsv : Smooth v := ⟨hvc, initial_velocity_smooth hg (fun x => (hv x).1),
    initial_velocity_smooth hp (fun x => (hv x).2)⟩
  refine ⟨h0, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hs] with t ht
    unfold quotient
    split
    · exact hsv
    exact (ht.affine hs.self_of_nhds _).scaled _
  · refine quotient_continuousAt hg ?_ ?_
    · intro x
      rw [h0]
      exact (hv x).1
    intro t ht x
    simp only [quotient, if_neg ht, line, scale, div_eq_mul_inv]
    ring
  · refine quotient_continuousAt hp ?_ ?_
    · intro x
      rw [h0]
      exact (hv x).2
    intro t ht x
    simp only [quotient, if_neg ht, line, scale, div_eq_mul_inv]
    ring
  refine quotient_continuousAt (spatial_smooth hg) ?_ ?_
  · intro x
    rw [h0]
    exact initial_velocity_dx hg (fun y => (hv y).1) x
  intro t ht x
  change deriv (quotient γ v t).g x = (deriv (γ t).g x - deriv (γ 0).g x) / t
  rw [quotient, if_neg ht, deriv_scale, deriv_g_line]
  ring

theorem SmoothVelocity.realizable (h : SmoothVelocity d v) : Realizable d v := by
  obtain ⟨γ, rfl, hc, hg, hp, hv⟩ := h
  refine ⟨quotient γ v, secant_of_smooth (hc.mono fun _ h => h.1) hg hp hv, ?_⟩
  filter_upwards [hc] with t ht
  rw [quotient_line]
  exact ht.2

theorem smoothVelocity_iff_realizable (hd : Smooth d) (hz : d.momentum = 0) :
    SmoothVelocity d v ↔ Realizable d v := by
  refine ⟨SmoothVelocity.realizable, fun h => ?_⟩
  obtain ⟨γ, h0, hs, hc, hg, hp, hv⟩ := h.curve hd hz
  exact ⟨γ, h0, Eventually.of_forall fun t => ⟨(hs t).circle, hc t⟩, hg, hp, hv⟩

theorem smoothVelocity_iff (hd : Smooth d) (hz : d.momentum = 0) :
    SmoothVelocity d v ↔ Tangent d v ∧ (generator d hd = zero → v.momentum = 0) :=
  (smoothVelocity_iff_realizable hd hz).trans (realizable_iff hd hz)

#print axioms SmoothVelocity
#print axioms quotient
#print axioms quotient_line
#print axioms secant_of_smooth
#print axioms SmoothVelocity.realizable
#print axioms smoothVelocity_iff_realizable
#print axioms smoothVelocity_iff

end ADM.Gowdy.ArealCurve
