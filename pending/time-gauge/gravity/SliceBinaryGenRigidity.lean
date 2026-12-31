import SliceBinaryGenRatio

/-! # Rigidity of an invisible binary geometry on an open patch of slopes -/
noncomputable section
namespace ADM.Slice.Sample.Binary
open Filter Set Pair
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1400000

variable {f g : Frame} {z : Jet}

private theorem tangent_mem (hf : z ∈ f.dom) : ∀ᶠ L in 𝓝 z.2, (z.1,L) ∈ f.dom :=
  (continuousAt_const.prodMk_nhds continuousAt_id).eventually (f.isOpen.eventually_mem hf)

private theorem tilt (hf : z ∈ f.dom) (D : J) :
    HasDerivAt (fun t : ℝ => f.n (z.1,z.2 + t • D)) (fderiv ℝ f.n z (0,D)) 0 := by
  have hJ : HasDerivAt (fun t : ℝ => z.2 + t • D) D 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const D).const_add z.2
  exact ((f.smoothAt hf).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 ((hasDerivAt_const (0:ℝ) z.1).prodMk hJ) (by simp)

private theorem tilt_tendsto (z : Jet) (D : J) :
    Tendsto (fun t : ℝ => z.2 + t • D) (𝓝 0) (𝓝 z.2) := by
  simpa only [zero_smul,add_zero] using
    (show Continuous (fun t : ℝ => z.2 + t • D) by fun_prop).continuousAt (x:=0) |>.tendsto

/-- Equality of normal speed through nearby tilts implies equality of the
whole normal, including its tangential part in ambient coordinates. -/
theorem normal_of_ratio (hf : z ∈ f.dom) (hg : z ∈ g.dom)
    (hr : ∀ᶠ L in 𝓝 z.2, ratio f g (z.1,L) = 1) : f.n z = g.n z := by
  apply f.pair_ext hf
  · rw [f.unit z hf,f.sym z hf (g.n z)]
    have he : -f.g z.1 (f.n z) (g.n z) = 1 := hr.self_of_nhds
    linarith only [he]
  intro u
  let D := (lower f z u).smulRight (f.n z)
  let Z (t : ℝ) : Jet := (z.1,z.2 + t • D)
  have h₀ : Z 0 = z := by simp [Z]
  have h₁ : HasDerivAt (fun t => f.g z.1 (f.n (Z t)))
      (f.g z.1 (fderiv ℝ f.n z (0,D))) 0 := by
    simpa only [ContinuousLinearMap.zero_apply,zero_add] using
      (hasDerivAt_const (0:ℝ) (f.g z.1)).clm_apply (tilt hf D)
  have h₂ : HasDerivAt (fun t => f.g z.1 (f.n (Z t)) (g.n (Z t))) 0 0 := by
    refine (hasDerivAt_const (0:ℝ) (-1:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(tilt_tendsto z D).eventually hr] with t ht
    change -f.g z.1 (f.n (Z t)) (g.n (Z t)) = 1 at ht
    simpa only [neg_neg] using congrArg Neg.neg ht
  have hd := (h₁.clm_apply (tilt hg D)).unique h₂
  change f.g z.1 (fderiv ℝ f.n z (0,D)) (g.n (Z 0)) +
    f.g z.1 (f.n (Z 0)) (fderiv ℝ g.n z (0,D)) = 0 at hd
  dsimp only [D] at hd
  rw [h₀,f.dn_tilt hf,up_lower hf,g.dn_vertical hg,f.orth z hf,add_zero] at hd
  rw [f.orth z hf,f.sym z hf (g.n z),hd]

theorem normal_of_response (hf : z ∈ f.dom) (hg : z ∈ g.dom)
    (hz : ∀ᶠ L in 𝓝 z.2, ∀ l, response f g (z.1,L) l = 0) : f.n z = g.n z := by
  apply normal_of_ratio hf hg
  filter_upwards [tangent_mem hf,tangent_mem hg,eventually_eventually_nhds.mpr hz]
    with L ha hb ht
  exact ratio_one ha hb ht

/-- If normals agree on a neighborhood of the immersion differential
at one event, differentiate the common normal to recover the induced metric. -/
theorem same_induced (hf : z ∈ f.dom) (hg : z ∈ g.dom)
    (hn : ∀ᶠ L in 𝓝 z.2, f.n (z.1,L) = g.n (z.1,L)) (u v : X) :
    f.g z.1 (z.2 u) (z.2 v) = g.g z.1 (z.2 u) (z.2 v) := by
  let D := (lower f z u).smulRight (f.n z)
  have h₀ : f.n z = g.n z := hn.self_of_nhds
  have heq : (fun t : ℝ => f.n (z.1,z.2 + t • D)) =ᶠ[𝓝 0]
      fun t : ℝ => g.n (z.1,z.2 + t • D) := (tilt_tendsto z D).eventually hn
  have he := (tilt hf D).unique ((tilt hg D).congr_of_eventuallyEq heq)
  dsimp only [D] at he
  rw [f.dn_tilt hf,up_lower hf,h₀,g.dn_tilt hg] at he
  have h := g.raise z hg (lower f z u) v
  rw [← he] at h
  exact h.symm

/-- Equality of normals through independent endpoint-preserving tilts
forces equality of the actual ambient bilinear forms at that event. -/
theorem same_metric (hf : z ∈ f.dom) (hg : z ∈ g.dom)
    (hn : ∀ᶠ L in 𝓝 z.2, f.n (z.1,L) = g.n (z.1,L)) :
    f.g z.1 = g.g z.1 := by
  have h₀ : f.n z = g.n z := hn.self_of_nhds
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  obtain ⟨r,u,ha⟩ := f.split hf a
  obtain ⟨s,v,hb⟩ := f.split hf b
  rw [ha,hb]
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    f.unit z hf,f.orth z hf,f.sym z hf (z.2 u) (f.n z),same_induced hf hg hn u v]
  rw [h₀,g.unit z hg,g.orth z hg,g.sym z hg (z.2 u) (g.n z),g.orth z hg]

/-- Invisibility at one event for all nearby immersion differentials
forces equality of the spacetime metrics there. -/
theorem metric_of_response (hf : z ∈ f.dom) (hg : z ∈ g.dom)
    (hz : ∀ᶠ L in 𝓝 z.2, ∀ l, response f g (z.1,L) l = 0) : f.g z.1 = g.g z.1 := by
  apply same_metric hf hg
  filter_upwards [tangent_mem hf,tangent_mem hg,eventually_eventually_nhds.mpr hz]
    with L ha hb ht
  exact normal_of_response ha hb ht

#print axioms normal_of_ratio
#print axioms normal_of_response
#print axioms same_induced
#print axioms same_metric
#print axioms metric_of_response
end ADM.Slice.Sample.Binary
