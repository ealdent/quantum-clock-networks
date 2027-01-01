import SliceContinuousUniformBase

/-! # Fréchet differentiation in the uniform norm for a compact family of frames -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1600000

variable {Ω : Type} [TopologicalSpace Ω] {F : Ω → Frame} {z : Jet}

namespace SmoothFamily
variable [CompactSpace Ω] (h : SmoothFamily F) (μ : V →L[ℝ] ℝ)

include h in
/-- One jet neighborhood controls all parameter values. -/
theorem uniform_derivative (hz : z ∈ Multi.common F) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 z, y ∈ Multi.common F ∧ ∀ w : Ω,
      ‖μ.comp (fderiv ℝ (F w).n y) - μ.comp (fderiv ℝ (F w).n z)‖ ≤ ε := by
  have hc : IsCompact ((univ : Set Ω) ×ˢ Metric.closedBall (0:Jet) 1) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  have ha : ∀ᶠ y in 𝓝 z, ∀ p ∈ ((univ : Set Ω) ×ˢ Metric.closedBall (0:Jet) 1),
      ‖μ (fderiv ℝ (F p.1).n y p.2) - μ (fderiv ℝ (F p.1).n z p.2)‖ ≤ ε := by
    apply hc.eventually_forall_of_forall_eventually
    intro p _
    have hd : ContinuousAt (fun a : Jet × Ω × Jet =>
        fderiv ℝ (F a.2.1).n a.1) (z,p) :=
      (h.derivative.continuousAt
        ((isOpen_univ.prod h.open_common).mem_nhds
          (show (p.1,z) ∈ univ ×ˢ Multi.common F from ⟨mem_univ _,hz⟩))).comp
        (x:=(z,p)) (f:=fun a : Jet × Ω × Jet => (a.2.1,a.1))
        ((continuous_fst.comp continuous_snd).prodMk continuous_fst).continuousAt
    have h₁ : ContinuousAt (fun a : Jet × Ω × Jet =>
        μ (fderiv ℝ (F a.2.1).n a.1 a.2.2)) (z,p) :=
      μ.continuous.continuousAt.comp
        (hd.clm_apply (continuous_snd.comp continuous_snd).continuousAt)
    have h₂ : ContinuousAt (fun a : Jet × Ω × Jet =>
        μ (fderiv ℝ (F a.2.1).n z a.2.2)) (z,p) :=
      (μ.continuous.comp (((h.derivative_slice hz).comp (continuous_fst.comp continuous_snd)).clm_apply
        (continuous_snd.comp continuous_snd))).continuousAt
    have ht := (h₁.sub h₂).norm
    exact (ht.eventually (gt_mem_nhds (by simpa only [sub_self,norm_zero] using he))).mono
      fun _ hp => le_of_lt hp
  filter_upwards [h.open_common.eventually_mem hz,ha] with y hy ha'
  refine ⟨hy,fun w => ContinuousLinearMap.opNorm_le_of_unit_norm he.le ?_⟩
  intro d hd
  exact ha' (w,d) ⟨mem_univ _,by simp [Metric.mem_closedBall,hd]⟩

theorem fderiv_N (hz : z ∈ Multi.common F) :
    HasFDerivAt (N F μ) (h.dN μ hz) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (h.uniform_derivative μ hz he)
  filter_upwards [Metric.ball_mem_nhds (0 : Jet) hr] with d hd
  have hy : z+d ∈ Metric.ball z r := by
    simpa only [Metric.mem_ball,dist_zero_right,dist_eq_norm,sub_zero,add_sub_cancel_left] using hd
  apply (ContinuousMap.norm_le _ (mul_nonneg he.le (norm_nonneg d))).mpr
  intro w
  have hh (y : Jet) (hY : y ∈ Metric.ball z r) :
      HasFDerivWithinAt (fun q => μ ((F w).n q)) (μ.comp (fderiv ℝ (F w).n y))
        (Metric.ball z r) y := by
    exact (μ.hasFDerivAt.comp y (((F w).smoothAt ((hb hY).1 w)).differentiableAt
      (by simp)).hasFDerivAt).hasFDerivWithinAt
  have ha := (convex_ball z r).norm_image_sub_le_of_norm_hasFDerivWithin_le' hh
    (fun y hY => (hb hY).2 w) (Metric.mem_ball_self hr) hy
  rw [add_sub_cancel_left] at ha
  rw [ContinuousMap.sub_apply,ContinuousMap.sub_apply,h.N_apply μ (hb hy).1,
    h.N_apply μ hz,dN_apply]
  exact ha

include h in
/-- No smoothness of p away from the basepoint is required. -/
theorem deriv_N {p : ℝ → Jet} {d : Jet} {u : C(Ω,ℝ)} (hp : HasDerivAt p d 0)
    (h0 : p 0 = z) (hz : z ∈ Multi.common F)
    (hu : ∀ w, u w = μ (fderiv ℝ (F w).n z d)) :
    HasDerivAt (fun t => N F μ (p t)) u 0 := by
  have he : u = h.dN μ hz d := ContinuousMap.ext hu
  rw [he]
  exact (h.fderiv_N μ hz).comp_hasDerivAt_of_eq 0 hp h0.symm

#print axioms uniform_derivative
#print axioms fderiv_N
#print axioms deriv_N
end SmoothFamily
end ADM.Slice.ContinuousMeter
