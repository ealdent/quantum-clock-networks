import ModularTime.AreaWindowPrimitive

/-! Chain rule for primitive data, with a continuous outer derivative.
On a short interval the mean value theorem gives one derivative
value. Uniform continuity controls the error against the L¹ speed.
Continuous induction adds the short intervals. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set MeasureTheory Filter Topology
open scoped Interval
set_option maxHeartbeats 1600000
variable {T u v : ℝ} {F f A a g : ℝ → ℝ}

theorem accumulated (hi : IntegrableOn f (Ioc 0 T)) :
    Primitive T (fun x => ∫ s in Ioc 0 x, f s) f := by
  refine ⟨hi,fun x _ => ?_⟩
  simp

theorem Primitive.difference (h : Primitive T F f) (hu : 0 ≤ u) (hv : v ≤ T) (hl : u ≤ v) :
    (∫ s in Ioc u v, f s) = F v-F u := by
  have h1 : IntegrableOn f (Ioc 0 u) := h.1.mono_set (Ioc_subset_Ioc le_rfl (hl.trans hv))
  have h2 : IntegrableOn f (Ioc u v) := h.1.mono_set (Ioc_subset_Ioc hu hv)
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mpr h1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr h2)
  rw [intervalIntegral.integral_of_le hu,intervalIntegral.integral_of_le hl,
    intervalIntegral.integral_of_le (hu.trans hl),h.2 u ⟨hu,hl.trans hv⟩,
    h.2 v ⟨hu.trans hl,hv⟩] at h3
  linarith only [h3]

theorem secant (hl : u ≤ v) (h : ContinuousOn F (Icc u v))
    (hd : ∀ x ∈ Icc u v, HasDerivAt A (a (F x)) (F x)) :
    ∃ c ∈ Icc u v, A (F v)-A (F u) = a (F c)*(F v-F u) := by
  have hi : [[F u,F v]] ⊆ F '' (Icc u v) := by
    simpa only [uIcc_of_le hl] using intermediate_value_uIcc
      (show ContinuousOn F [[u,v]] by rwa [uIcc_of_le hl])
  have he {x : ℝ} (hx : x ∈ [[F u,F v]]) : HasDerivAt A (a x) x := by
    obtain ⟨t,ht,rfl⟩ := hi hx
    exact hd t ht
  have hc := continuousOn_of_forall_continuousAt
    (f:=A) (s:=[[F u,F v]]) (fun x hx => (he hx).continuousAt)
  rcases lt_trichotomy (F u) (F v) with h | h | h
  · rw [uIcc_of_le h.le] at hi he hc
    obtain ⟨x,hx,h1⟩ := exists_hasDerivAt_eq_slope A a h hc
      (fun x hx => he (Ioo_subset_Icc_self hx))
    obtain ⟨c,hc,rfl⟩ := hi (Ioo_subset_Icc_self hx)
    exact ⟨c,hc,((eq_div_iff (sub_pos.mpr h).ne').mp h1).symm⟩
  · exact ⟨u,left_mem_Icc.mpr hl,by rw [h,sub_self,sub_self,mul_zero]⟩
  rw [uIcc_of_ge h.le] at hi he hc
  obtain ⟨x,hx,h1⟩ := exists_hasDerivAt_eq_slope A a h hc
    (fun x hx => he (Ioo_subset_Icc_self hx))
  obtain ⟨c,hc,rfl⟩ := hi (Ioo_subset_Icc_self hx)
  exact ⟨c,hc,by linarith only [(eq_div_iff (sub_pos.mpr h).ne').mp h1]⟩

theorem local_integral_bound (ht : 0 ≤ T) (hc : ContinuousOn F (Icc 0 T))
    (hi : IntegrableOn g (Ioc 0 T)) {δ : ℝ} (hδ : 0 < δ)
    (hl : ∀ u v : ℝ, 0 ≤ u → v ≤ T → u ≤ v → v-u < δ →
      F v-F u ≤ ∫ s in Ioc u v, g s) :
    F T-F 0 ≤ ∫ s in Ioc 0 T, g s := by
  let G (x : ℝ) := ∫ s in Ioc 0 x, g s
  let S := {x | F x-F 0 ≤ G x}
  have hs : IsClosed (S ∩ Icc 0 T) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le (hc.sub continuousOn_const) ((accumulated hi).continuous ht)
  have h0 : 0 ∈ S := by simp [S,G]
  apply hs.Icc_subset_of_forall_mem_nhdsWithin h0 _ (right_mem_Icc.mpr ht)
  intro x hx
  have he : ∀ᶠ y in 𝓝[>] x, y < min T (x+δ) :=
    (eventually_lt_nhds (lt_min hx.2.2 (lt_add_of_pos_right _ hδ))).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,he] with y hy hy'
  have hj : x ≤ y := le_of_lt hy
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hy'
  have h3 := hl x y hx.2.1 h1.le hj (by linarith only [h2])
  rw [(accumulated hi).difference hx.2.1 h1.le hj] at h3
  change F y-F 0 ≤ G y
  change F y-F x ≤ G y-G x at h3
  linarith only [h3,show F x-F 0 ≤ G x from hx.1]

end ModularTime.Gowdy.Window
