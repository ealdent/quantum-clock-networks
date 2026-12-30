import TorusSpacetimeJets

/-! # Volume and reciprocal jets from metric jets -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Spacetime
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000


open Wheeler
open TorusModuli.Hamilton.Force (local_jet inverse_jet sym_jet)
open EinsteinKinetic (MatJet)

theorem determinants0 {z : ℝ → Q} {V : Tensor R} (hq : MatJet (fun t => (g (z t)).q) V) :
    JetVariation (fun t => (g (z t)).w) ((g (z 0)).dw (ADM.both (g (z 0)).b V)) ∧
    JetVariation (fun t => (g (z t)).v) ((g (z 0)).dv (ADM.both (g (z 0)).b V)) := by
  have hv := local_jet hq metric.v
  have hw := TorusModuli.Hamilton.Force.inverse_jet hq
  have hs := sym_jet (fun t => (g (z t)).sq) hq
  simp only [read_v,velocity_v,project_pack (V,0) hs,unpack_pack] at hv
  rw [velocity_w,project_pack (V,0) hs,unpack_pack] at hw
  exact ⟨hw,hv⟩

theorem determinants1 {z : ℝ → Q} {f : Leaf} {V : Tensor R}
    (hq : MatJet (fun t => (g (z t)).q) V)
    (hz : g (z 0) = f.m) (he : V = f.N • ((2:R) • f.K) + lie chart f.X f.m.q) :
    JetVariation (fun t => (g (z t)).w)
      (f.N * (-(f.S + diag f.J) * f.m.w) + chart.dir f.X f.m.w) ∧
    JetVariation (fun t => (g (z t)).v)
      (f.N * ((f.S + diag f.J) * f.m.v) + chart.dir f.X f.m.v) := by
  have hd := determinants0 hq
  rw [hz,he,f.volume_derivative,f.reciprocal_derivative] at hd
  exact hd

#print axioms determinants0
#print axioms determinants1

end ADM.Quantum.TorusAtlas.Spacetime
