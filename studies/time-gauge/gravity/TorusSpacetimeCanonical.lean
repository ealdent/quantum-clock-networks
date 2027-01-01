import TorusSpacetimeVolume

/-! # The normal evolution equations on a differentiable solution -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Spacetime
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 370000

variable {s c : ℝ} {u : Atlas s c} {d : State} {b : Gauge u}
  {γ : ℝ → State} {τ : ℝ}
open TorusMetric Homogeneous


open Wheeler
open TorusModuli.Hamilton (motion)
open TorusModuli.Hamilton.Force (local_jet inverse_jet sym_jet)
open EinsteinKinetic (MatJet)

private theorem metric_time (h : ADMAt b γ τ) :
    let f := leaf b (γ τ)
    MatJet (fun t => (path b γ τ t).m.q)
      (f.N • f.qRate + flow chart f.X f.m.q) := by
  have hq := metric_jet h
  rw [metric_eq,← (leaf b (γ τ)).coordinate_metric] at hq
  exact hq

private theorem pi_time (h : ADMAt b γ τ) :
    let f := leaf b (γ τ)
    MatJet (fun t => (path b γ τ t).w.P)
      (f.N • f.pRate (constR R (3*c^2/16)) + flow chart f.X f.w.P) := by
  have hp := h.physical_jet
  rw [p_eq h] at hp
  exact hp

private theorem determinants (h : ADMAt b γ τ) :
    let f := leaf b (γ τ)
    JetVariation (fun t => (path b γ τ t).m.w)
      (f.N * (-(f.S + diag f.J) * f.m.w) + chart.dir f.X f.m.w) ∧
    JetVariation (fun t => (path b γ τ t).m.v)
      (f.N * ((f.S + diag f.J) * f.m.v) + chart.dir f.X f.m.v) := by
  intro f
  let z := fun t => u.z (γ (τ+t))
  have hz : g (z 0) = f.m := by simp only [z,add_zero,f,leaf]
  have hd := determinants1 (z := z) (metric_jet h) hz (metric_eq b (γ τ))
  simp only [path,leaf]
  exact hd

theorem evolution (h : ADMAt b γ τ) :
    Evolution (path b γ τ) (constR R (3*c^2/16)) :=
  from_jets (Λ := constR R (3*c^2/16)) (start b γ τ)
    (metric_time h) (pi_time h) (determinants h).1 (determinants h).2

#print axioms evolution

end ADM.Quantum.TorusAtlas.Spacetime
