import TorusSpacetimeAtlas
import TorusSpacetimeRates

/-! # The normal evolution equations hold for actual smooth atlas data -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Spacetime
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

variable {s c : ℝ} {u : Atlas s c} {d : State} {b : Gauge u}
  {γ : ℝ → State} {τ : ℝ}
open TorusMetric Homogeneous

open TorusModuli.Hamilton (motion)
open TorusModuli.Hamilton.Force (local_jet inverse_jet sym_jet)
open EinsteinKinetic (MatJet)

theorem Leaf.motion_eq (f : Leaf) :
    ((2:R) • f.K) =
      ((2:R) * f.m.w) • (ADM.both f.m.q f.w.P - (half R * pair f.m.q f.w.P) • f.m.q) := by
  rw [f.K_eq,f.diag_L,Metric.tau]
  funext i j
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem metric_eq (b : Gauge u) (d : State) :
    let f := leaf b d
    motion (u.z d) (b.N d) (b.shift d) (u.W d).P =
      f.N • ((2:R) • f.K) + lie chart f.X f.m.q := by
  dsimp only
  rw [Leaf.motion_eq]
  simp only [motion,leaf]

theorem p_eq (h : ADMAt b γ τ) :
    let f := leaf b (γ τ)
    physicalRate b (γ τ) = f.N • f.pRate (constR R (3*c^2/16)) + flow chart f.X f.w.P := by
  dsimp only
  rw [Leaf.coordinate_momentum]
  exact force_eq h

theorem from_jets {F : ℝ → Leaf} {f : Leaf} {Λ : R} (he : F 0 = f)
    (hq : MatJet (fun t => (F t).m.q) (f.N • f.qRate + flow chart f.X f.m.q))
    (hp : MatJet (fun t => (F t).w.P) (f.N • f.pRate Λ + flow chart f.X f.w.P))
    (hw : JetVariation (fun t => (F t).m.w)
      (f.N * (-(f.S + diag f.J) * f.m.w) + chart.dir f.X f.m.w))
    (hv : JetVariation (fun t => (F t).m.v)
      (f.N * ((f.S + diag f.J) * f.m.v) + chart.dir f.X f.m.v)) :
    Evolution F Λ := by
  subst f
  exact ⟨fun i j => hq i j,fun i j => hp i j,hw,hv⟩


#print axioms from_jets
#print axioms metric_eq
#print axioms p_eq

end ADM.Quantum.TorusAtlas.Spacetime
