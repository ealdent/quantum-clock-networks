import TorusHelixIntrinsic

/-! # Two metric readouts on a common forward time interval -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Helix
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000

variable {s c : ℝ} {u : Atlas s c} {d : State} {z : Q}
  {A B : Tensor R} {x y : R}

private theorem rise {f : ℝ → ℝ} (hf : ContDiffAt ℝ 1 f 0) (hp : 0 < deriv f 0) :
    ∀ᶠ r in 𝓝 (0:ℝ), 0 < deriv f r := by
  have he : ContinuousAt (deriv f) 0 :=
    ((hf.fderiv_right (m := 0) (by simp)).continuousAt).clm_apply continuousAt_const
  exact he.eventually (lt_mem_nhds hp)

structure Clock (u : Atlas s c) (p ε : ℝ) (Y : ℝ → Params) : Prop
    extends Trajectory u (kick s p) ε Y where
  kick_ne : p ≠ 0
  amp : StrictMonoOn (amplitude ∘ Y) (Ioo (-ε) ε)
  root : StrictMonoOn (signed ∘ Y) (Ioo (-ε) ε)

variable {p ε : ℝ} {Y : ℝ → Params}

theorem Trajectory.clock (h : Trajectory u (kick s p) ε Y)
    (hp : p ≠ 0) (hv : 0 < velocity u (kick s p)) :
    ∃ η, Clock u p η Y := by
  have hm := isOpen_Ioo.mem_nhds h.start
  have hc := (h.smooth.contDiffAt hm).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have hi := (h.prepared 0 h.start).ball
  have ht := rise ((show ContDiffAt ℝ 1 amplitude (Y 0) from componentMap.contDiff.contDiffAt).comp 0 hc)
    (h.launch_rate.deriv.symm ▸ hv)
  have hp₀ : 0 < factor (kick s p) := by rw [← h.initial]; exact factor_pos hi
  have hu := rise ((signed_smooth hi).comp 0 hc) (by
    rw [h.signed_rate.deriv]; exact mul_pos hv hp₀)
  obtain ⟨η,hη,ha⟩ := Metric.mem_nhds_iff.mp ((eventually_mem_set.mpr hm).and (ht.and hu))
  rw [Real.ball_eq_Ioo,zero_sub,zero_add] at ha
  have he : Ioo (-η) η ⊆ Ioo (-ε) ε := fun _ hy => (ha hy).1
  refine ⟨η,⟨hη,h.initial,fun t hy => h.prepared t (he hy),fun t hy => h.ode t (he hy)⟩,hp,?_,?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun t hy => ?_) (fun _ hy =>
      (ha (interior_subset hy)).2.1)
    exact (componentMap.continuous.continuousAt.comp
      (h.ode t (he hy)).continuousAt).continuousWithinAt
  · refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun t hy => ?_) (fun _ hy =>
      (ha (interior_subset hy)).2.2)
    exact ((signed_smooth (h.prepared t (he hy)).ball).continuousAt.comp
      (h.ode t (he hy)).continuousAt).continuousWithinAt

/-- Arbitrarily small nonzero canonical momentum suffices. -/
theorem clock_exists (u : Atlas s c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p ε Y, |p| < δ ∧ Clock u p ε Y := by
  obtain ⟨_,_,U,ho,h₀,Φ,_,hΦ,_⟩ := family u
  obtain ⟨p,hp,ha,hu,hv⟩ := launch u hδ (ho.mem_nhds h₀)
  obtain ⟨ε,hh⟩ := (hΦ _ hu).clock hp hv
  exact ⟨p,ε,Φ _,ha,hh⟩

#print axioms clock_exists

end ADM.Quantum.TorusAtlas.Helix
