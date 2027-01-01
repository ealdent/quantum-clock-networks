import OscillatorEnergy

/-! # Exact differentiability domain of the proper-displacement group -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator
open TorusSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2100


open MeasureTheory
variable {m : ℝ}

theorem clock_joint (m : ℝ) : Continuous (fun v : Space × ℝ => clock m v.2 v.1) := by
  rw [continuous_iff_continuousAt]
  intro v
  refine ((clock_strong m v.1).comp continuous_snd |>.tendsto v).congr_dist ?_
  simp only [Function.comp_apply,Isometry.dist_eq (LinearIsometryEquiv.isometry _)]
  simpa only [dist_self] using
    ((continuous_const (y:=v.1)).dist continuous_fst).tendsto v

theorem graph_induct (hm : 0 < m) {x y : Space} (h : (x,y) ∈ (energy hm).graph)
    {C : Space × Space → Prop} (hc : IsClosed {v | C v})
    (hp : ∀ p, C (embed p,embed (generator m 1 p))) : C (x,y) := by
  rw [←energy_closure hm] at h
  refine closure_minimal (s:=((energyCore m).graph : Set (Space × Space))) ?_ hc h
  intro v hv
  obtain ⟨z,ex,ey⟩ := (energyCore m).mem_graph_iff.mp hv
  obtain ⟨p,rfl⟩ := denseEquiv.surjective z
  rw [energyCore_apply] at ey
  exact (Prod.ext ex ey : (embed p,embed (generator m 1 p)) = v) ▸ hp p

theorem clock_integral (hm : 0 < m) {x y : Space} (h : (x,y) ∈ (energy hm).graph) (t : ℝ) :
    (∫ s in (0:ℝ)..t, Complex.I • clock m s y) = clock m t x - x := by
  have hc : Continuous (fun y : Space => ∫ s in (0:ℝ)..t, Complex.I • clock m s y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun y : Space => fun s : ℝ => Complex.I • clock m s y)
      (continuous_const.smul (clock_joint m)) _ _
  refine graph_induct hm h
    (C:=fun v => (∫ s in (0:ℝ)..t, Complex.I • clock m s v.2) = clock m t v.1 - v.1)
    (isClosed_eq (hc.comp continuous_snd)
      (((clock m t).continuous.comp continuous_fst).sub continuous_fst)) ?_
  intro p
  have hd : Continuous (fun s : ℝ => Complex.I • clock m s (embed (generator m 1 p))) :=
    continuous_const.smul (clock_strong _ _)
  simpa only [clock_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => clock_core m s p)
      (hd.intervalIntegrable 0 t)

theorem clock_derivative_iff (hm : 0 < m) (x y : Space) (t : ℝ) :
    (x,y) ∈ (energy hm).graph ↔
      HasDerivAt (fun s : ℝ => clock m s x) (Complex.I • clock m t y) t := by
  constructor
  · intro h
    have hd : Continuous (fun s : ℝ => Complex.I • clock m s y) :=
      continuous_const.smul (clock_strong _ _)
    have he := intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable 0 t)
      hd.stronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt
    simpa only [clock_integral hm h,sub_add_cancel] using he.add_const x
  · intro hd
    apply (energy_test hm x y).mpr
    intro p
    have k := hd.inner ℂ (clock_core m t p)
    simp only [LinearIsometryEquiv.inner_map_map,inner_smul_left,inner_smul_right,
      Complex.conj_I] at k
    have e := k.unique (hasDerivAt_const t (⟪x,embed p⟫_ℂ))
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination -e

theorem vacuum_eigen (hm : 0 < m) : (embed 1,0) ∈ (energy hm).graph := by
  simpa only [generator_vacuum,map_zero] using energy_core hm 1

#print axioms clock_derivative_iff
#print axioms vacuum_eigen
end ADM.Quantum.HalfFock.Oscillator
