import GowdyOperatorContinuity

/-!
# An additive, jointly continuous two-area observable on the common core
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Physical Renorm Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

open UV (freq freq_pos)

variable {s a b t : ℝ}

theorem energy_add {k : ℝ} (hk : 0 < k) (s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) (f : Packet) :
    Packet.energy (integrated k s a b) f + Packet.energy (integrated k s b t) f =
      Packet.energy (integrated k s a t) f := by
  obtain ⟨h₁,h₂,h₃⟩ := raw_integrable hk s ha hb
  obtain ⟨g₁,g₂,g₃⟩ := raw_integrable hk s hb ht
  simp only [Packet.energy_action,integrated,Form.integral]
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ g₁,
    ← intervalIntegral.integral_add_adjacent_intervals h₂ g₂,
    ← intervalIntegral.integral_add_adjacent_intervals h₃ g₃]
  push_cast
  module

theorem site_add {k : ℝ} (hk : 0 < k) (s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) (z : Label) :
    siteEnergy (integrated k s a b) (integratedCounter k a b) z +
      siteEnergy (integrated k s b t) (integratedCounter k b t) z =
      siteEnergy (integrated k s a t) (integratedCounter k a t) z := by
  have h : integratedCounter k a b + integratedCounter k b t = integratedCounter k a t :=
    intervalIntegral.integral_add_adjacent_intervals
      (counter_integrable hk ha hb) (counter_integrable hk hb ht)
  simp only [siteEnergy]
  rw [← energy_add hk s ha hb ht,← energy_add hk s ha hb ht,←h,
    ket₂_add_left,ket₂_add_right,Complex.ofReal_add]
  module

theorem add_actions (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (w : Modes) :
    (accumulated hs ha hb).act w + (accumulated hs hb ht).act w =
      (accumulated hs ha ht).act w := by
  rw [Prescription.act,Prescription.act,Prescription.act,
    ←((accumulated hs ha hb).term_sum w).tsum_add ((accumulated hs hb ht).term_sum w)]
  refine tsum_congr fun i => ?_
  simp only [Prescription.term,localAct,accumulated]
  rw [←map_add,site_add (freq_pos i) s ha hb ht]

theorem motion_add (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (x : test) :
    motion s a b x + motion s b t x = motion s a t x := by
  refine test_induction (P := fun y => motion s a b y + motion s b t y = motion s a t y)
    x ?_ ?_ ?_ ?_
  · intro w
    rw [motion_eq hs ha hb,motion_eq hs hb ht,motion_eq hs ha ht,
      Prescription.evaluate_packet,Prescription.evaluate_packet,Prescription.evaluate_packet,
      ←map_add,add_actions]
  · simp
  · intro u v hu hv
    simp only [map_add]
    rw [← hu,← hv]
    abel
  · intro c u hu
    simp only [map_smul,←smul_add,hu]

theorem motion_self (hs : 0 < s) (ht : 0 < t) (x : test) : motion s t t x = 0 :=
  add_left_cancel (by simpa only [add_zero] using motion_add hs ht ht ht x :
    motion s t t x + motion s t t x = motion s t t x + 0)

theorem motion_joint (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (x : test) :
    ContinuousAt (fun z : ℝ × ℝ => motion s z.1 z.2 x) (a,t) := by
  have h₁ : ContinuousAt (fun z : ℝ × ℝ => motion s s z.1 x) (a,t) :=
    (motion_continuous hs hs ha x).tendsto.comp (continuous_fst.tendsto (a,t))
  have h₂ : ContinuousAt (fun z : ℝ × ℝ => motion s s z.2 x) (a,t) :=
    (motion_continuous hs hs ht x).tendsto.comp (continuous_snd.tendsto (a,t))
  apply (h₂.sub h₁).congr
  filter_upwards [(continuous_fst.tendsto (a,t)).eventually (lt_mem_nhds ha),
    (continuous_snd.tendsto (a,t)).eventually (lt_mem_nhds ht)] with z hz hu
  rw [← motion_add hs hs hz hu x,add_sub_cancel_left]

theorem nearby_nonzero (hs : 0 < s) (ht : 0 < t) {x : test} (hx : ‖x.val‖ = 1) :
    ∀ᶠ u in 𝓝[≠] t, motion s t u x ≠ 0 := by
  have he := (corrected_slope_diverges hs ht ht hx (fun _ => 0)).eventually
    (eventually_gt_atTop 0)
  filter_upwards [he] with u hu
  intro h
  simp only [slope_def_module,corrected,zero_smul,add_zero,motion_self hs ht x,h,
    sub_zero,smul_zero,norm_zero,lt_self_iff_false] at hu

theorem nearby_vacuum_nonzero (hs : 0 < s) (ht : 0 < t) :
    ∀ᶠ u in 𝓝[≠] t, changeVector s t u ≠ 0 := by
  filter_upwards [nearby_nonzero hs ht (x := ⟨Physical.vacuum,test_vacuum⟩) vacuum_unit,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with u hu h
  rwa [motion_vacuum hs ht h] at hu

#print axioms energy_add
#print axioms site_add
#print axioms add_actions
#print axioms motion_add
#print axioms motion_self
#print axioms motion_joint
#print axioms nearby_nonzero
#print axioms nearby_vacuum_nonzero
end ADM.Gowdy.Operator
