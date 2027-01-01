import TorusRicciEikonal

/-! # Smooth clock and proper-time calibration on causal tangents -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous.Einstein
open TorusSpace Wheeler Filter Set
open TorusMetric
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}


variable {γ : ℝ → State} {t ε p : ℝ} {j : Fin 5}

private theorem uniform_near (h : Clock u j p ε γ) (ht : t ∈ Ioo (-ε) ε) (x : Point) :
    timeField u γ =ᶠ[𝓝 (t,x)] (fun y : Event => clockValue u (γ y.1) 0) := by
  filter_upwards [continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht)] with y hy
  exact clockValue_uniform (h.pure _ hy) (h.inside _ hy) y.2 0

theorem smooth (h : Clock u j p ε γ) (ht : t ∈ Ioo (-ε) ε) (x : Point) :
    ContDiffAt ℝ ∞ (timeField u γ) (t,x) := by
  obtain ⟨b⟩ := gauge_exists u
  let f : ℝ → ℝ := fun y => clockValue u (γ y) 0
  have hd : ContDiffOn ℝ ∞ f (Ioo (-ε) ε) := by
    refine (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mpr ⟨fun y hy =>
      (time_rate h b hy 0).differentiableAt.differentiableWithinAt,?_⟩
    have hl : ContDiffOn ℝ ∞ (fun y => -(c * eval 0 (b.N (γ y))) / |c|) (Ioo (-ε) ε) := by
      intro y hy
      have hn : ContDiffAt ℝ ∞ (fun r => eval 0 (b.N (γ r))) y :=
        ((h.adm b hy).regular.lapse 0).comp y (f := fun r => (r,0))
          (contDiffAt_id.prodMk contDiffAt_const)
      exact (((contDiffAt_const.mul hn).neg).div_const _).contDiffWithinAt
    refine hl.congr fun y hy => ?_
    change deriv (fun r => clockValue u (γ r) 0) y = _
    rw [(time_rate h b hy 0).deriv]
    apply (eq_div_iff (abs_pos.mpr u.branch).ne').mpr
    rw [mul_comm,← abs_mul,abs_of_neg (b.oriented _ _)]
  exact ((hd.contDiffAt (isOpen_Ioo.mem_nhds ht)).comp (t,x)
    (f := Prod.fst) contDiffAt_fst).congr_of_eventuallyEq (uniform_near h ht x)

theorem differential (h : Clock u j p ε γ) (b : Gauge u) (ht : t ∈ Ioo (-ε) ε)
    (x : Point) : HasFDerivAt (timeField u γ)
      (|eval 0 (b.N (γ t))| • ContinuousLinearMap.fst ℝ ℝ Point) (t,x) :=
  by
    have e := HasDerivAt.comp_hasFDerivAt (f := Prod.fst) (h₂ := fun y => clockValue u (γ y) 0)
      (t,x) (time_rate h b ht 0) (ContinuousLinearMap.fst ℝ ℝ Point).hasFDerivAt
    exact e.congr_of_eventuallyEq (uniform_near h ht x)

/-- The normal clock rate squared exceeds the proper rate squared
by the positive spatial kinetic term. -/
theorem calibration (h : Clock u j p ε γ) (b : Gauge u) (ht : t ∈ Ioo (-ε) ε)
    (x : Point) (v : Tangent) :
    (fderiv ℝ (timeField u γ) (t,x) v)^2 + line b (γ t) x v v =
      line b (γ t) x (0,v.2) (0,v.2) := by
  have he : eval 0 (b.N (γ t)) = eval x (b.N (γ t)) := by
    rw [((h.pure _ ht).gauge (h.inside _ ht) b).1,map_smul,map_smul,map_one,map_one]
  have hx : spatial b (γ t) x v = v.2 := by
    have hz : (fun i => eval x (b.shift (γ t) i)) = (0:Point) :=
      funext fun i => by rw [((h.pure _ ht).gauge (h.inside _ ht) b).2,
        Pi.zero_apply,map_zero,Pi.zero_apply]
    rw [spatial_eq,hz,smul_zero,add_zero]
  rw [(differential h b ht x).fderiv,he,line_eq,line_eq,hx]
  simp only [ContinuousLinearMap.smul_apply,show ContinuousLinearMap.fst ℝ ℝ Point v = v.1 from rfl,smul_eq_mul,mul_pow,
    sq_abs,spatial_eq,zero_smul,add_zero]
  ring

theorem causal (h : Clock u j p ε γ) (b : Gauge u) (ht : t ∈ Ioo (-ε) ε)
    (x : Point) {v : Tangent} (hv : 0 < v.1) (hc : line b (γ t) x v v ≤ 0) :
    Real.sqrt (-line b (γ t) x v v) ≤ fderiv ℝ (timeField u γ) (t,x) v ∧
    (Real.sqrt (-line b (γ t) x v v) = fderiv ℝ (timeField u γ) (t,x) v ↔ v.2 = 0) := by
  have hf : 0 < fderiv ℝ (timeField u γ) (t,x) v := by
    rw [(differential h b ht x).fderiv]
    exact mul_pos (abs_pos.mpr (right_ne_zero_of_mul (b.oriented (γ t) 0).ne)) hv
  have hd := calibration h b ht x v
  by_cases h0 : v.2 = 0
  · rw [h0,Prod.mk_zero_zero,map_zero] at hd
    have he : -line b (γ t) x v v = (fderiv ℝ (timeField u γ) (t,x) v)^2 := by linarith
    simp [he,Real.sqrt_sq hf.le,h0]
  · have hs := spacelike b (γ t) x h0
    have hl := (Real.sqrt_lt (neg_nonneg.mpr hc) hf.le).mpr (show -line b (γ t) x v v <
      (fderiv ℝ (timeField u γ) (t,x) v)^2 by linarith)
    exact ⟨hl.le,iff_of_false hl.ne h0⟩

#print axioms smooth
#print axioms differential
#print axioms calibration
#print axioms causal
end ADM.Quantum.TorusAtlas.Homogeneous.Einstein
