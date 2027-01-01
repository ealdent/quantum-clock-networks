import TorusStripe
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Smooth averages on the compact periodic cell, with Banach parameters -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000

open MeasureTheory

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E × ℝ → F} {x : E} {l r : ℝ} {n : ℕ}

omit [NormedSpace ℝ E] in
private theorem tube {P : E × ℝ → Prop}
    (h : ∀ t ∈ Icc l r, ∀ᶠ y in 𝓝 (x,t), P y) :
    ∀ᶠ z in 𝓝 x, ∀ t ∈ Icc l r, P (z,t) := by
  have hu : ({x} : Set E) ×ˢ Icc l r ⊆ interior {y | P y} := by
    rintro ⟨w,t⟩ ⟨(e : w = x),ht⟩
    subst w
    exact mem_interior_iff_mem_nhds.mpr (h t ht)
  obtain ⟨U,V,hU,_,hx,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc isOpen_interior hu
  filter_upwards [hU.mem_nhds (hx (mem_singleton x))] with z hz t ht
  exact interior_subset (hUV (show (z,t) ∈ U ×ˢ V from ⟨hz,hV ht⟩))

private theorem regularity (h : ∀ t ∈ Icc l r, ContDiffAt ℝ n f (x,t)) :
    ∀ᶠ z in 𝓝 x, ∀ t ∈ Icc l r, ContDiffAt ℝ n f (z,t) :=
  tube fun t ht => (h t ht).eventually (by simp)

private theorem section_cont (h : ∀ t ∈ Icc l r, ContDiffAt ℝ n f (x,t)) :
    ContinuousOn (fun t => f (x,t)) (Icc l r) :=
  fun t ht => ((h t ht).continuousAt.comp
    (f:=fun v => (x,v)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

private theorem dominated (h : ∀ t ∈ Icc l r, ContDiffAt ℝ n f (x,t)) :
    ∃ A : ℝ, ∀ᶠ z in 𝓝 x, ∀ t ∈ Icc l r, ‖f (z,t)‖ ≤ A := by
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (section_cont h)
  refine ⟨A+1,tube (P:=fun w => ‖f w‖ ≤ A+1) ?_⟩
  exact fun t ht => ((h t ht).continuousAt.norm.eventually
    (gt_mem_nhds ((hA t ht).trans_lt (lt_add_one _)))).mono fun _ h => h.le

private theorem integral_cont (hl : l ≤ r)
    (h : ∀ t ∈ Icc l r, ContDiffAt ℝ n f (x,t)) :
    ContinuousAt (fun y => ∫ t in l..r, f (y,t)) x := by
  obtain ⟨A,hA⟩ := dominated h
  refine intervalIntegral.continuousAt_of_dominated_interval
    (F:=fun y t => f (y,t)) (bound:=fun _ => A) ?_ ?_ intervalIntegrable_const ?_
  · rw [uIoc_of_le hl]
    exact (regularity h).mono fun _ hy =>
      ((section_cont hy).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · rw [uIoc_of_le hl]
    exact hA.mono fun _ hy => ae_of_all _ fun t ht => hy t (Ioc_subset_Icc_self ht)
  · rw [uIoc_of_le hl]
    exact ae_of_all _ fun t ht => (h t (Ioc_subset_Icc_self ht)).continuousAt.comp
      (f:=fun v => (v,t)) (continuousAt_id.prodMk continuousAt_const)

private def dx (f : E × ℝ → F) (y : E × ℝ) : E →L[ℝ] F :=
  (fderiv ℝ f y).comp (ContinuousLinearMap.inl ℝ E ℝ)

private theorem dx_smooth (h : ∀ t ∈ Icc l r, ContDiffAt ℝ ((n:WithTop ℕ∞)+1) f (x,t)) :
    ∀ t ∈ Icc l r, ContDiffAt ℝ n (dx f) (x,t) := by
  intro t ht
  exact ((h t ht).fderiv_right le_rfl).clm_comp contDiffAt_const

private theorem integral_derivative (hl : l ≤ r)
    (h : ∀ t ∈ Icc l r, ContDiffAt ℝ ((n:WithTop ℕ∞)+1) f (x,t)) :
    HasFDerivAt (fun y => ∫ t in l..r, f (y,t)) (∫ t in l..r, dx f (x,t)) x := by
  have h₁ : ∀ t ∈ Icc l r, ContDiffAt ℝ ((n+1:ℕ) : WithTop ℕ∞) f (x,t) := by
    simpa only [Nat.cast_add,Nat.cast_one] using h
  have h₂ := dx_smooth h
  obtain ⟨A,hA⟩ := dominated h₂
  obtain ⟨δ,hδ,hu⟩ := Metric.mem_nhds_iff.mp (hA.and (regularity h₁))
  simp only [intervalIntegral.integral_of_le hl]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜:=ℝ) (F:=fun y t => f (y,t))
    (F':=fun y t => dx f (y,t)) (bound:=fun _ => A) hδ ?_ ?_ ?_ ?_ (integrableOn_const ?_) ?_
  · exact (regularity h₁).mono fun _ hy =>
      ((section_cont hy).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · exact ((section_cont h₁).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  · exact ((section_cont h₂).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht y hy =>
      (hu hy).1 t (Ioc_subset_Icc_self ht)
  · exact ne_of_lt measure_Ioc_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht y hy
    have hd := ((hu hy).2 t (Ioc_subset_Icc_self ht)).differentiableAt (by simp)
    exact hd.hasFDerivAt.comp y ((hasFDerivAt_id (𝕜:=ℝ) (x:=y)).prodMk
      (hasFDerivAt_const (𝕜:=ℝ) t y))

theorem integral_smooth (hl : l ≤ r) (h : ∀ t ∈ Icc l r, ContDiffAt ℝ n f (x,t)) :
    ContDiffAt ℝ n (fun y => ∫ t in l..r, f (y,t)) x := by
  induction n generalizing F with
  | zero =>
    obtain ⟨U,hU,oU,hx⟩ := mem_nhds_iff.mp (regularity h)
    exact contDiffAt_zero.mpr ⟨U,oU.mem_nhds hx,fun y hy =>
      (integral_cont hl (hU hy)).continuousWithinAt⟩
  | succ n ih =>
    have hh := regularity h
    rw [Nat.cast_succ] at h ⊢
    refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_,?_,ih (dx_smooth h)⟩
    exact ⟨_,hh,fun y hy => integral_derivative hl (by simpa only [Nat.cast_succ] using
      (show ∀ t ∈ Icc l r, ContDiffAt ℝ (↑(n+1:ℕ)) f (y,t) from hy))⟩

end

#print axioms integral_smooth

theorem smooth_avg {f : State → R} {d : State} (hf : Local.JointAt d f) :
    ContDiffAt ℝ 2 (fun y => avg (f y)) d := by
  simp only [avg_apply]
  apply ContDiffAt.div_const
  let a := (0:ℝ)
  let b := 2 * Real.pi
  have h : a ≤ b := Real.two_pi_pos.le
  refine integral_smooth (n:=2) (f:=fun q : State × ℝ =>
    ∫ y in a..b, ∫ z in a..b, eval ![q.2,y,z] (f q.1)) h ?_
  intro x _
  refine integral_smooth (n:=2) (f:=fun q : (State × ℝ) × ℝ =>
    ∫ z in a..b, eval ![q.1.2,q.2,z] (f q.1.1)) h ?_
  intro y _
  refine integral_smooth (n:=2) (f:=fun q : ((State × ℝ) × ℝ) × ℝ =>
    eval ![q.1.1.2,q.1.2,q.2] (f q.1.1.1)) h ?_
  intro z _
  have hc : ContDiff ℝ 2 (fun q : ((State × ℝ) × ℝ) × ℝ =>
      (q.1.1.1, (![q.1.1.2,q.1.2,q.2] : Point))) := by
    apply ContDiff.prodMk (by fun_prop)
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp <;> fun_prop
  exact ((hf ![x,y,z]).contDiffAt (n:=2)).comp (((d,x),y),z) hc.contDiffAt

#print axioms smooth_avg

end ADM.Quantum.TorusAtlas.Stripe
