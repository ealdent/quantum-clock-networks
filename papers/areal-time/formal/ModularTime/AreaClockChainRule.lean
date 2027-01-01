import ModularTime.AreaClockChain

/-! Integrate a pointwise speed bound along any primitive, including
velocities defined almost everywhere. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1650000
variable {T : ℝ} {F f A a g : ℝ → ℝ}

theorem Primitive.outer_bound (h : Primitive T F f) (ht : 0 ≤ T)
    (hd : ∀ x ∈ Icc 0 T, HasDerivAt A (a (F x)) (F x))
    (hc : ContinuousOn (a ∘ F) (Icc 0 T))
    (hi : IntegrableOn g (Ioc 0 T))
    (hb : ∀ᵐ s ∂volume.restrict (Ioc 0 T), a (F s)*f s ≤ g s) :
    A (F T)-A (F 0) ≤ ∫ s in Ioc 0 T, g s := by
  have hf := h.continuous ht
  have ha : ContinuousOn (A ∘ F) (Icc 0 T) := fun x hx =>
    (hd x hx).continuousAt.comp_continuousWithinAt (hf x hx)
  have hp (ε : ℝ) (hε : 0 < ε) :
      A (F T)-A (F 0) ≤ (∫ s in Ioc 0 T, g s)+ε*(∫ s in Ioc 0 T, |f s|) := by
    obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε hε
    have hj : IntegrableOn (fun s => ε*|f s|) (Ioc 0 T) := h.1.abs.const_mul _
    rw [← integral_const_mul,← integral_add hi hj]
    apply local_integral_bound ht ha (hi.add hj) hδ
    intro u v hu0 hv huv hl
    have hs : Icc u v ⊆ Icc 0 T := Icc_subset_Icc hu0 hv
    have hn : Ioc u v ⊆ Ioc 0 T := Ioc_subset_Ioc hu0 hv
    obtain ⟨c,hc',hm⟩ := secant huv (hf.mono hs) (fun x hx => hd x (hs hx))
    simp only [Function.comp_apply]
    rw [hm,← h.difference hu0 hv huv,← integral_const_mul]
    apply integral_mono_ae ((h.1.mono_set hn).const_mul _) ((hi.mono_set hn).add (hj.mono_set hn))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hn hb,
      ae_restrict_mem (μ:=volume) measurableSet_Ioc] with s hb' hs'
    have hs'' := Ioc_subset_Icc_self hs'
    have h1 : dist c s < δ := by
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith only [hc'.1,hc'.2,hs''.1,hs''.2,hl]
    have h2 := hu c (hs hc') s (hs hs'') h1
    rw [Real.dist_eq,Function.comp_apply,Function.comp_apply] at h2
    have h3 : (a (F c)-a (F s))*f s ≤ ε*|f s| := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right h2.le (abs_nonneg _)
    simp only [Pi.add_apply]
    linarith only [h3,hb']
  have hl : Tendsto (fun ε : ℝ => (∫ s in Ioc 0 T, g s)+ε*(∫ s in Ioc 0 T, |f s|))
      (𝓝[>] 0) (𝓝 (∫ s in Ioc 0 T, g s)) := by
    simpa only [ContinuousWithinAt,zero_mul,add_zero] using (show ContinuousAt (fun ε : ℝ =>
      (∫ s in Ioc 0 T, g s)+ε*(∫ s in Ioc 0 T, |f s|)) 0 by fun_prop).continuousWithinAt
        (s:=Ioi 0)
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hp ε hε

theorem Primitive.chain (h : Primitive T F f)
    (hd : ∀ x ∈ Icc 0 T, HasDerivAt A (a (F x)) (F x))
    (hc : ContinuousOn (a ∘ F) (Icc 0 T)) :
    Primitive T (A ∘ F) (fun x => a (F x)*f x) := by
  have hi : IntegrableOn (fun x => a (F x)*f x) (Ioc 0 T) := by
    simpa only [Function.comp_apply,mul_comm] using h.1.mul_continuousOn_of_subset
      hc measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
  refine ⟨hi,?_⟩
  intro x hx
  have hs : Icc 0 x ⊆ Icc 0 T := Icc_subset_Icc le_rfl hx.2
  have hn := hi.mono_set (Ioc_subset_Ioc le_rfl hx.2)
  have h1 := (h.sub hx).outer_bound hx.1 (fun z hz => hd z (hs hz)) (hc.mono hs)
    hn (Filter.Eventually.of_forall (fun _ => le_rfl))
  have h2 := (h.sub hx).outer_bound hx.1 (a:=fun t => -a t)
    (fun z hz => (hd z (hs hz)).neg) (hc.mono hs).neg hn.neg
    (Filter.Eventually.of_forall fun _ => by simp only [Pi.neg_apply,neg_mul,le_refl])
  simp only [Pi.neg_apply,integral_neg] at h2
  simp only [Function.comp_apply]
  linarith only [h1,h2]

end ModularTime.Gowdy.Window
