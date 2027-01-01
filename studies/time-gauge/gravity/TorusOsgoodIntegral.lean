import TorusOsgoodLinear

/-! # A signed, merely integrable source with a single accumulated balance error

The first integral gives a continuous majorant of the measured energy.
The second integrates its supporting line and is differentiable in the
interior. No derivative or continuity of the measured energy is needed. -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

set_option maxHeartbeats 700000
variable {t : ℝ} {Y G : ℝ → ℝ}

theorem subinterval (hg : IntervalIntegrable G volume 0 T) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable G volume 0 t := by
  apply hg.mono_set
  rw [uIcc_of_le ht.1,uIcc_of_le (ht.1.trans ht.2)]
  exact Icc_subset_Icc_right ht.2

theorem primitive_continuous (ht : 0 ≤ T) (hg : IntervalIntegrable G volume 0 T) :
    ContinuousOn (fun s => A + ∫ x in (0:ℝ)..s, G x) (Icc 0 T) := by
  rw [← uIcc_of_le ht]
  exact continuousOn_const.add
    (intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc)

theorem primitive_deriv (hG : ContinuousOn G (Icc 0 T)) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => A + ∫ x in (0:ℝ)..s, G x) (G t) t := by
  have hg : IntervalIntegrable G volume 0 T :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le (ht.1.le.trans ht.2.le)]; exact hG)
  exact (intervalIntegral.integral_hasDerivAt_right
    (subinterval hg (Ioo_subset_Icc_self ht))
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hG.mono Ioo_subset_Icc_self) t ht)
    (hG.continuousAt (Icc_mem_nhds ht.1 ht.2))).const_add A

theorem forward_pos (hD : 0 < D) (ha : 0 < A) (hc : 0 ≤ C) (ht : 0 ≤ T)
    (hg : IntervalIntegrable G volume 0 T)
    (hy : ∀ t ∈ Icc 0 T, 0 ≤ Y t)
    (he : ∀ t ∈ Icc 0 T, Y t ≤ A + ∫ u in (0:ℝ)..t, G u)
    (hp : ∀ t ∈ Icc 0 T, G t ≤ C * phi D (Y t))
    (hb : bound D C T A ≤ D / exp 1) : Y T ≤ bound D C T A := by
  let V := fun t => A + ∫ r in (0:ℝ)..t, G r
  let g := fun t => slope D C A t * V t + C*bound D C t A
  let W := fun t => A + ∫ r in (0:ℝ)..t, g r
  have hV : ContinuousOn V (Icc 0 T) := primitive_continuous ht hg
  have hS : Continuous (slope D C A) := by unfold slope level; fun_prop
  have hB : Continuous (fun t => bound D C t A) :=
    continuous_iff_continuousAt.mpr fun t => (bound_deriv hD ha C t).continuousAt
  have hG : ContinuousOn g (Icc 0 T) :=
    (hS.continuousOn.mul hV).add (continuousOn_const.mul hB.continuousOn)
  have hi : IntervalIntegrable g volume 0 T :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht]; exact hG)
  have h₁ (r) (hr : r ∈ Icc 0 T) : G r ≤ g r := by
    refine (hp r hr).trans ((support hD ha hc (hy r hr) r).trans ?_)
    exact add_le_add_right (mul_le_mul_of_nonneg_left (he r hr)
      (slope_nonneg hD ha hc hb hr.2)) _
  have hw (t) (h : t ∈ Icc 0 T) : V t ≤ W t :=
    add_le_add_left (intervalIntegral.integral_mono_on h.1 (subinterval hg h)
      (subinterval hi h) (fun r hr => h₁ r ⟨hr.1,hr.2.trans h.2⟩)) A
  have h₂ (t) (h : t ∈ Ioo 0 T) : g t ≤ slope D C A t * W t + C*bound D C t A :=
    add_le_add_right (mul_le_mul_of_nonneg_left (hw t (Ioo_subset_Icc_self h))
      (slope_nonneg hD ha hc hb h.2.le)) _
  have hh : W T ≤ bound D C T A :=
    linear_bound hD ha ht (primitive_continuous ht hi) (by simp [W])
      (fun _ he => primitive_deriv hG he) h₂
  exact (he T (right_mem_Icc.mpr ht)).trans ((hw T (right_mem_Icc.mpr ht)).trans hh)

/-- For any nonnegative budget, including zero. An upper cap is needed
only to remove the minimum when the bound itself is large. -/
theorem forward (hD : 0 < D) (ha : 0 ≤ A) (hc : 0 ≤ C) (ht : 0 ≤ T)
    (hg : IntervalIntegrable G volume 0 T)
    (hy : ∀ t ∈ Icc 0 T, 0 ≤ Y t)
    (he : ∀ t ∈ Icc 0 T, Y t ≤ A + ∫ u in (0:ℝ)..t, G u)
    (hp : ∀ t ∈ Icc 0 T, G t ≤ C * phi D (Y t)) :
    min (Y T) (D/exp 1) ≤ bound D C T A := by
  refine ge_of_tendsto ((bound_continuous D C T).continuousWithinAt
    (s := Ioi A) (x:=A)).tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hab : A < b := hb
  rcases le_total (D/exp 1) (bound D C T b) with h | h
  · exact (min_le_right _ _).trans h
  exact (min_le_left _ _).trans (forward_pos hD (ha.trans_lt hab) hc ht hg hy
    (fun t et => (he t et).trans (add_le_add_right hab.le _)) hp h)

#print axioms forward_pos
#print axioms forward
end ADM.Quantum.Osgood
