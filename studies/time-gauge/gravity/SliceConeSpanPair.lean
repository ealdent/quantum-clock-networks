import SliceConeSpanGraph

/-! # One separation constant for all pairs on the spatial torus -/
noncomputable section
namespace ADM.Slice.LocalAction.Torus
open Filter Set ContinuousMeter Endpoint.TwoSite
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1500000

variable {Ω : Type} {F : Ω → Frame} {b : ℝ}

/-- One explicit constant, allowing both horizontal times to vary near b.
The two events can be arbitrarily close in the spatial torus. -/
theorem EU.cone_radius {r : ℝ} (hr : 0 < r)
    (hm : ∀ p : X, ∀ Z : Jet, ‖Z‖ < r → jet (horizontal b) p + Z ∈ Multi.common F)
    (x y : X) (u t : ℝ) (hu : |u-b| < r/2)
    (ht : |t-u| < r/(π+2) * chord x y) :
    ∃ B ∈ EU F spatial, jet B x = jet (horizontal u) x ∧ jet B y = jet (horizontal t) y := by
  have hr' := half_pos hr
  have hπ : 0 < π+2 := by positivity
  have hg : (π+2)/(r/2) * |t-u| / 2 < chord x y := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ hπ] at ht
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by norm_num : (0:ℝ) < 2),div_lt_iff₀ hr']
    nlinarith
  obtain ⟨i,a,hi⟩ := chord_coordinate hg
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hi
  have hne : ConeGraph.coord i a y ≠ ConeGraph.coord i a x :=
    sub_ne_zero.mp (abs_pos.mp (lt_of_le_of_lt (by positivity) hi))
  have he := ConeGraph.bridge_realizes hne u t
  refine ⟨slopeGraph (ConeGraph.bridge i a x y u t),?_,
    graph_at_flat (he.smooth.differentiable (by simp) x) he.left he.slope_left,
    graph_at_flat (he.smooth.differentiable (by simp) y) he.right he.slope_right⟩
  refine EU.of_height hr hm he.smooth he.periodic (fun z => ?_)
  obtain ⟨hv,hd⟩ := ConeGraph.bridge_small hr' hi z
  refine ⟨(abs_sub_le _ u _).trans_lt ?_,hd.trans (half_lt_self hr)⟩
  linarith

variable [TopologicalSpace Ω]

/-- Any horizontal reference slice admits a time window and a uniform
linear cone about it. This proof only uses the common-patch part of H. -/
theorem EU.cone_near (H : SmoothFamily F) (hper : Periodic F spatial)
    (ha : horizontal b ∈ EU F spatial) :
    ∃ k : ℝ, 0 < k ∧ ∀ (x y : X) (u t : ℝ), |u-b| < k → |t-u| < k * chord x y →
      ∃ B ∈ EU F spatial, jet B x = jet (horizontal u) x ∧ jet B y = jet (horizontal t) y := by
  obtain ⟨r,hr,hm⟩ := margin H hper ha.1
  refine ⟨min (r/2) (r/(π+2)),by positivity,fun x y u t hu ht => ?_⟩
  exact EU.cone_radius hr hm x y u t (lt_min_iff.mp hu).1
    (ht.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (chord_nonneg _ _)))

theorem EU.cone (H : SmoothFamily F) (hper : Periodic F spatial)
    (ha : horizontal 0 ∈ EU F spatial) :
    ∃ k : ℝ, 0 < k ∧ ∀ (x y : X) (t : ℝ), |t| < k * chord x y →
      ∃ B ∈ EU F spatial, jet B x = jet (horizontal 0) x ∧ jet B y = jet (horizontal t) y := by
  obtain ⟨k,hk,h⟩ := EU.cone_near H hper ha
  exact ⟨k,hk,fun x y t ht => h x y 0 t (by simpa using hk) (by simpa using ht)⟩

#print axioms EU.cone_radius
#print axioms EU.cone_near
#print axioms EU.cone

end ADM.Slice.LocalAction.Torus
