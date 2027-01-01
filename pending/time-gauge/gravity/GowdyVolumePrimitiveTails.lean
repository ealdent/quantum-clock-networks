import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Vanishing boundary values of an integrable primitive

Integrability of the increment density gives finite limits at both
ends of the line. A nonzero limit would bound the norm of the primitive
away from zero on a whole half-line, contradicting integrability.
-/
noncomputable section
namespace ADM.Gowdy.VolumePrimitive
open Filter Set MeasureTheory
open scoped ComplexConjugate
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : ℝ → V} {v : V}

private theorem moving_interval {l : Filter ℝ} [l.IsCountablyGenerated]
    (s : ℝ → ℝ) (t : ℝ → ℝ) {S : Set ℝ} (hS : MeasurableSet S) (hg : Integrable g)
    (h : ∀ x : ℝ, ∀ᶠ r in l, x ∈ Ioc (s r) (t r) ↔ x ∈ S) :
    Tendsto (fun r => ∫ x in Ioc (s r) (t r), g x) l (𝓝 (∫ x in S, g x)) := by
  have ht : Tendsto (fun r => ∫ x : ℝ, (Ioc (s r) (t r)).indicator g x)
      l (𝓝 (∫ x : ℝ, S.indicator g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖)
      (Eventually.of_forall fun _ => (hg.indicator measurableSet_Ioc).1)
      (Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
        norm_indicator_le_norm_self _ _) hg.norm ?_
    refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [h x] with r hr
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx,indicator_of_mem (hr.mpr hx)]
    rw [indicator_of_notMem hx,indicator_of_notMem (mt hr.mp hx)]
  simpa only [integral_indicator measurableSet_Ioc,integral_indicator hS] using ht

omit [NormedSpace ℝ V] in
private theorem top_zero (hf : Integrable f) (h : Tendsto f atTop (𝓝 v)) : v = 0 := by
  by_contra hn
  have hv : 0 < ‖v‖/2 := half_pos (norm_pos_iff.mpr hn)
  obtain ⟨a,ha⟩ := eventually_atTop.mp
    (h.norm.eventually (lt_mem_nhds (show ‖v‖/2 < ‖v‖ by linarith)))
  have hs : Ici a ⊆ {x | ‖v‖/2 ≤ ‖f x‖} := fun x hx => (ha x hx).le
  have he := (measure_mono hs).trans_lt (hf.measure_norm_ge_lt_top hv)
  rw [Real.volume_Ici] at he
  exact lt_irrefl _ he

omit [NormedSpace ℝ V] in
private theorem bot_zero (hf : Integrable f) (h : Tendsto f atBot (𝓝 v)) : v = 0 := by
  by_contra hn
  have hv : 0 < ‖v‖/2 := half_pos (norm_pos_iff.mpr hn)
  obtain ⟨a,ha⟩ := eventually_atBot.mp
    (h.norm.eventually (lt_mem_nhds (show ‖v‖/2 < ‖v‖ by linarith)))
  have hs : Iic a ⊆ {x | ‖v‖/2 ≤ ‖f x‖} := fun x hx => (ha x hx).le
  have he := (measure_mono hs).trans_lt (hf.measure_norm_ge_lt_top hv)
  rw [Real.volume_Iic] at he
  exact lt_irrefl _ he

theorem tails (hf : Integrable f) (hg : Integrable g)
    (hd : ∀ a b, f b - f a = ∫ t in a..b, g t) :
    Tendsto f atBot (𝓝 0) ∧ Tendsto f atTop (𝓝 0) ∧ (∫ t, g t) = 0 := by
  have h₁ : Tendsto f atBot (𝓝 (f 0 - ∫ x in Iic 0, g x)) := by
    have hi : Tendsto (fun r : ℝ => ∫ x in Ioc r 0, g x) atBot
        (𝓝 (∫ x in Iic 0, g x)) := by
      refine moving_interval (fun r => r) (fun _ => 0) measurableSet_Iic hg fun x => ?_
      filter_upwards [eventually_lt_atBot x] with r hr
      exact ⟨fun hx => hx.2,fun hx => ⟨hr,hx⟩⟩
    refine (hi.const_sub (f 0)).congr' ?_
    filter_upwards [eventually_le_atBot (0:ℝ)] with r hr
    rw [← intervalIntegral.integral_of_le hr,← hd,sub_sub_cancel]
  have h₂ : Tendsto f atTop (𝓝 ((∫ x in Ioi 0, g x) + f 0)) := by
    have hi : Tendsto (fun r : ℝ => ∫ x in Ioc 0 r, g x) atTop
        (𝓝 (∫ x in Ioi 0, g x)) := by
      refine moving_interval (fun _ => 0) (fun r => r) measurableSet_Ioi hg fun x => ?_
      filter_upwards [eventually_ge_atTop x] with r hr
      exact ⟨fun hx => hx.1,fun hx => ⟨hx,hr⟩⟩
    refine (hi.add_const (f 0)).congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    rw [← intervalIntegral.integral_of_le hr,← hd,sub_add_cancel]
  have e₁ := bot_zero hf h₁
  have e₂ := top_zero hf h₂
  refine ⟨e₁ ▸ h₁,e₂ ▸ h₂,?_⟩
  rw [← integral_add_compl (measurableSet_Iic (a := (0:ℝ))) hg,compl_Iic,
    ← sub_eq_zero.mp e₁,add_comm]
  exact e₂

#print axioms tails

end ADM.Gowdy.VolumePrimitive
