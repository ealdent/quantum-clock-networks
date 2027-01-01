import SliceWeylPulseUnitary

/-! # Compact-time convergence and the strong generator on finite-particle vectors -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Pulse
open Filter Set
open Bounded
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000
variable {n N : ℕ} {a b : Mode → ℂ} {x : Core}

variable (ha : Summable (fun k => ‖a k‖^2)) (h0 : ∀ i, a (0,i) = 0)

theorem U_uniform (T : ℝ) (x : Space) :
    TendstoUniformlyOn (fun N t => kick t (B N a ha h0) x)
      (fun t => U a ha h0 t x) atTop (Ioo (-T) T) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  have he3 : 0 < ε/3 := by positivity
  obtain ⟨y,hy⟩ := core_dense.exists_dist_lt x he3
  obtain ⟨n,hn⟩ := has_cap y
  filter_upwards [cap_limit ha h0 n T ‖embed y‖ he3] with N hN t ht
  have hd := hN t (abs_lt.mpr ht).le y hn le_rfl
  rw [← U_series_eq,← dist_eq_norm] at hd
  rw [dist_comm]
  refine (dist_triangle _ (kick t (B N a ha h0) (embed y)) _).trans_lt ?_
  refine lt_of_le_of_lt (add_le_add le_rfl (dist_triangle _ (U a ha h0 t (embed y)) _)) ?_
  rw [cutoff_distance,U_dist,dist_comm (embed y)]
  linarith only [hd,hy]

theorem U_continuous (x : Space) : Continuous (fun t => U a ha h0 t x) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨hl,hr⟩ := abs_lt.mp (lt_add_one |t|)
  refine ((U_uniform ha h0 (|t|+1) x).continuousOn ?_).continuousAt (Ioo_mem_nhds hl hr)
  exact Eventually.of_forall fun N t _ =>
    ((GroupLaw.phase_deriv (B N a ha h0) t).continuousAt.clm_apply
      (continuousAt_const (y := x))).continuousWithinAt

theorem U_joint : Continuous (fun p : ℝ × Space => U a ha h0 p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hc := ((U_continuous ha h0 p.2).comp
    (continuous_fst : Continuous (fun q : ℝ × Space => q.1))).tendsto p
  refine hc.congr_dist ?_
  simp only [Function.comp_apply,U_dist]
  exact tendsto_iff_dist_tendsto_zero.mp (continuous_snd.tendsto p) |>.congr'
    (Eventually.of_forall fun q => dist_comm _ _)

theorem U_law : GroupLaw (U a ha h0) :=
  ⟨U_joint ha h0,U_zero ha h0,U_add ha h0,U_inner ha h0⟩

theorem U_deriv (x : Core) (t : ℝ) :
    HasDerivAt (fun r => U a ha h0 r (embed x))
      (Complex.I • U a ha h0 t (embed (radiation a ha h0 x))) t := by
  rw [← map_smul]
  refine hasDerivAt_of_tendstoLocallyUniformlyOn
    (f := fun N r => kick r (B N a ha h0) (embed x))
    isOpen_Ioo (U_uniform ha h0 (|t|+1) (Complex.I • embed (radiation a ha h0 x))).tendstoLocallyUniformlyOn
    ?_ (fun r _ => U_limit ha h0 r (embed x)) (abs_lt.mp (lt_add_one |t|))
  filter_upwards [B_eventually ha h0 x] with N hN r _
  have hd := ((ContinuousLinearMap.apply ℂ Space (embed x)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    r (GroupLaw.phase_deriv (B N a ha h0) r)
  simpa only [Function.comp_def,ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.apply_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.smul_apply,hN] using hd

#print axioms U_uniform
#print axioms U_law
#print axioms U_deriv

end ADM.Slice.Tidal.Fock.Pulse
