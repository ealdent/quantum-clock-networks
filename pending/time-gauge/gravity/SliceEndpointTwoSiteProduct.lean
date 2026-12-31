import SliceEndpointTwoSiteBase

/-! # Ordered action on the product of two centered coordinates -/
noncomputable section
namespace ADM.Slice.Endpoint.TwoSite

open Filter Set ContinuousMeter Pair
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1500000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {F : Ω → Frame} {D : Readout Ω E}
  {x y : X} {P Q : X → ℝ} {A U : Surface} {μ ν : V →L[ℝ] ℝ}
  {𝒟 : Submodule ℂ (Surface → E)} {K L : Module.End ℂ ↥𝒟} {h : ℝ}

variable {Ψ : ↥𝒟} {v : E} {k : ℂ}

omit [CompleteSpace E] in
theorem probe_swap (x y : X) (A : Surface) (μ ν : V →L[ℝ] ℝ) (v : E) :
    probe x y A μ ν v = probe y x A ν μ v := by
  funext B
  rw [probe,probe,mul_comm]

theorem component_deriv (A B U : Surface) (x : X) (μ : V →L[ℝ] ℝ) :
    HasDerivAt (fun t => μ (line B U t x - A x)) (μ (U x)) 0 := by
  have h : HasDerivAt (fun t => line B U t x - A x) (U x) 0 := by
    simpa only [line_apply,one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (U x)).const_add (B x)).sub_const (A x)
  exact μ.hasFDerivAt.comp_hasDerivAt 0 h

omit [CompleteSpace E] in
theorem probe_deriv (A B U : Surface) (x y : X) (μ ν : V →L[ℝ] ℝ) (v : E) :
    HasDerivAt (fun t => probe x y A μ ν v (line B U t))
      ((μ (U x) * ν (B y - A y) + μ (B x - A x) * ν (U y)) • v) 0 := by
  simpa only [line_zero] using ((component_deriv A B U x μ).mul
    (component_deriv A B U y ν)).smul_const v

omit [CompleteSpace E] in
theorem probe_flat (A U : Surface) (x y : X) (μ ν : V →L[ℝ] ℝ) (v : E) :
    HasDerivAt (fun t => probe x y A μ ν v (line A U t)) 0 0 := by
  simpa only [sub_self,map_zero,mul_zero,zero_mul,add_zero,zero_smul] using
    probe_deriv A A U x y μ ν v

theorem Pulses.still (hp : Pulses P Q x y) (f : Frame) (A : Surface) (t : ℝ) :
    line A (deform f P 0 A) t =ᶠ[𝓝 y] A := by
  filter_upwards [hp.right₁] with r hr
  simp [line_apply,deform,hr]

theorem Pulses.preserved (hp : Pulses P Q x y) (f : Frame) (A : Surface) (t : ℝ) :
    jet (line A (deform f P 0 A) t) y = jet A y :=
  Prod.ext (hp.still f A t).eq_of_nhds (hp.still f A t).fderiv_eq

omit [CompleteSpace E] [CompactSpace Ω] in
theorem inner_along (H : SmoothFamily F) (hp : Pulses P Q x y) (ha : Fits F x y A)
    (hv : Ψ.val = probe x y A μ ν v) (η : Ω) (t : ℝ) :
    let C := line A (deform (F η) P 0 A) t
    Along Ψ.val C (fun ξ => deform (F ξ) Q 0 C)
      (N F ν (jet A y)) ((t * μ ((F η).n (jet A x))) • v) := by
  intro C ξ
  have hx : μ (C x - A x) = t * μ ((F η).n (jet A x)) := by
    simp [C,line_apply,deform,hp.left₁.self_of_nhds]
  have hy : C y = A y := (hp.still _ _ _).eq_of_nhds
  have he : ν (deform (F ξ) Q 0 C y) = N F ν (jet A y) ξ := by
    rw [H.N_apply _ ha.2.2,deform,hp.preserved _ _ _,hp.right₂.self_of_nhds]
    simp
  rw [hv]
  convert probe_deriv A C (deform (F ξ) Q 0 C) x y μ ν v using 1
  rw [hy,sub_self,map_zero,mul_zero,zero_add,hx,he,smul_smul,mul_comm]

/-- Along an outer pulse the section is zero at the other site. Thus even
an arbitrary surface-dependent zero-order term in the inner action drops
out identically before differentiation. -/
theorem outer_along (H : SmoothFamily F) (hp : Pulses P Q x y) (ha : Fits F x y A)
    (hL : Rule F D x y L k (fun ξ => deform (F ξ) Q 0))
    (hv : Ψ.val = probe x y A μ ν v) :
    Along (L Ψ).val A (fun η => deform (F η) P 0 A)
      (N F μ (jet A x)) (k • D.avg (N F ν (jet A y)) v) := by
  obtain ⟨B,hB⟩ := hL
  intro η
  have hd := (hasDerivAt_id' (0:ℝ)).smul_const
    (N F μ (jet A x) η • (k • D.avg (N F ν (jet A y)) v))
  rw [one_smul] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [ha.near H η hp.smooth₁] with t ht
  have hz : Ψ.val (line A (deform (F η) P 0 A) t) = 0 := by
    rw [hv,probe,(hp.still _ _ _).eq_of_nhds,sub_self,map_zero,mul_zero,zero_smul]
  rw [hB Ψ _ ht _ _ (inner_along H hp ha hv η t),hz,map_zero,add_zero,
    H.N_apply _ ha.1.2,ContinuousLinearMap.map_smul_of_tower,smul_comm k,smul_smul]

#print axioms probe_flat
#print axioms inner_along
#print axioms outer_along
end ADM.Slice.Endpoint.TwoSite
