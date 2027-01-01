import TorusMovingWeylFrame
import TorusRateRicci

/-! # Smooth spacetime curvature on a smooth path through the atlas ball -/
noncomputable section
namespace ADM.Quantum.Motion.Moving.Weyl
open TorusSpace TorusAtlas
open TorusAtlas.Homogeneous (Tangent RegularAt)
open TorusAtlas.Spacetime (Axis)
open scoped ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c τ : ℝ} {u : Atlas s c} {b : Gauge u} {γ : ℝ → TorusAtlas.State}

/-- Apply the local inverse formula before restricting to the time path. -/
private theorem inverse_joint {d : TorusAtlas.State} (hd : Ball s u.t d) (i j : I) :
    Local.JointAt d (fun y => (g (u.z y)).b i j) := by
  have hq : Local.TensorRegular d u.z (fun _ => metric.q) :=
    fun k l => Local.coordinate k l (fun x => u.analytic_q hd x k l)
  have hw : Local.JointAt d (fun y => (g (u.z y)).w) := u.analytic_w hd
  have hb := Local.inverse_regular hq (Local.volume (Local.det_regular hq) hw).1
  simpa only [read_b] using (hb i j).read

theorem inverse_smooth (hd : Ball s u.t (γ τ)) (hg : ContDiffAt ℝ ∞ γ τ)
    (x : Point) (i j : Axis) :
    ContDiffAt ℝ ∞ (fun y : Tangent => Spacetime.Geometry.inverse u γ y.1 y.2 i j) (τ,x) := by
  cases i <;> cases j
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const
  · rename_i i j
    have hc : ContDiffAt ℝ ∞ (fun y : Tangent => (γ y.1,y.2)) (τ,x) :=
      (hg.comp (τ,x) contDiffAt_fst).prodMk contDiffAt_snd
    exact ((inverse_joint hd i j x).contDiffAt (n := ∞)).comp (τ,x) hc

theorem metric_smooth (h : RegularAt b γ τ) (x : Point) (i j : Axis) :
    ContDiffAt ℝ ∞ (fun y : Tangent => Spacetime.Geometry.metric b γ y.1 y.2 i j) (τ,x) :=
  line_smooth h x (frame_smooth h x i) (frame_smooth h x j)

theorem koszul_smooth (h : RegularAt b γ τ) (x : Point) (i j k : Axis) :
    ContDiffAt ℝ ∞ (fun y : Tangent => Spacetime.Geometry.koszulForm b γ y.1 y.2 i j k)
      (τ,x) := by
  have hd (i j k : Axis) : ContDiffAt ℝ ∞
      (fun y : Tangent => Spacetime.Geometry.dMetric b γ y.1 y.2 i j k) (τ,x) :=
    along_smooth (fun t p => Spacetime.Geometry.metric b γ t p j k)
      (frame_smooth h x i) (metric_smooth h x j k)
  have hb (i j k : Axis) : ContDiffAt ℝ ∞
      (fun y : Tangent => Spacetime.Geometry.bracketPair b γ y.1 y.2 i j k) (τ,x) :=
    line_smooth h x (commutator_smooth h x i j) (frame_smooth h x k)
  exact (((((hd i j k).add (hd j k i)).sub (hd k i j)).add (hb i j k)).sub
    (hb j k i)).add (hb k i j)

theorem connection_smooth (b : Gauge u) (hd : Ball s u.t (γ τ)) (hg : ContDiffAt ℝ ∞ γ τ)
    (x : Point) (k i j : Axis) :
    ContDiffAt ℝ ∞ (fun y : Tangent => Spacetime.Geometry.connection b γ y.1 y.2 k i j)
      (τ,x) := by
  have h := Homogeneous.path_regular b hd hg
  unfold Spacetime.Geometry.connection
  exact ContDiffAt.sum fun l _ =>
    (inverse_smooth hd hg x k l).mul (contDiffAt_const.mul (koszul_smooth h x i j l))

/-- Directly differentiate the Koszul connection of the spacetime line element. -/
theorem riemann_smooth (b : Gauge u) (hd : Ball s u.t (γ τ)) (hg : ContDiffAt ℝ ∞ γ τ)
    (x : Point) (i j k l : Axis) :
    ContDiffAt ℝ ∞ (fun y : Tangent => Spacetime.Geometry.riemann b γ y.1 y.2 i j k l)
      (τ,x) := by
  have h := Homogeneous.path_regular b hd hg
  have hc := connection_smooth b hd hg x
  have hD (k l : Axis) := along_smooth (fun t p => Spacetime.Geometry.connection b γ t p i l j)
    (frame_smooth h x k) (hc i l j)
  have hb := coframe_smooth h x (commutator_smooth h x k l)
  unfold Spacetime.Geometry.riemann
  exact ((hD k l).sub (hD l k)).add (ContDiffAt.sum fun a _ =>
    (((hc a l j).mul (hc i k a)).sub ((hc a k j).mul (hc i l a))).sub
      ((hb a).mul (hc i a j)))

#print axioms inverse_smooth
#print axioms metric_smooth
#print axioms koszul_smooth
#print axioms connection_smooth
#print axioms riemann_smooth

end ADM.Quantum.Motion.Moving.Weyl
