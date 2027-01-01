import TorusHomogeneousPair
import TorusRateInput

/-! # Joint spacetime regularity along any smooth curve in the atlas -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open TensorForm (Index)
open LatticeLift LatticeReduced
open LatticeAtlas (Free Sequence coefficient site)
open TorusModuli (Hom Input)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}

variable {γ : ℝ → State} {τ : ℝ}

/-- Joint regularity of the physical metric, shifted and true momenta,
lapse and shift at every spatial point, in the selected clock parameter. -/
structure RegularAt (b : Gauge u) (γ : ℝ → State) (τ : ℝ) : Prop where
  metric : ∀ i j x, ContDiffAt ℝ ∞ (fun y : ℝ × Point =>
    eval y.2 (u.q (γ y.1) i j)) (τ,x)
  shifted : ∀ i j x, ContDiffAt ℝ ∞ (fun y : ℝ × Point =>
    eval y.2 (u.P (γ y.1) i j)) (τ,x)
  physical : ∀ i j x, ContDiffAt ℝ ∞ (fun y : ℝ × Point =>
    eval y.2 ((u.W (γ y.1)).P i j)) (τ,x)
  lapse : ∀ x, ContDiffAt ℝ ∞ (fun y : ℝ × Point =>
    eval y.2 (b.N (γ y.1))) (τ,x)
  shift : ∀ j x, ContDiffAt ℝ ∞ (fun y : ℝ × Point =>
    eval y.2 (b.shift (γ y.1) j)) (τ,x)

theorem path_regular (b : Gauge u) (hd : Ball s u.t (γ τ)) (hg : ContDiffAt ℝ ∞ γ τ) :
    RegularAt b γ τ := by
  have hg' (x : Point) :
      ContDiffAt ℝ ∞ (fun y : ℝ × Point => (γ y.1,y.2)) (τ,x) :=
    (hg.comp (τ,x) contDiffAt_fst).prodMk contDiffAt_snd
  have hc (x : Point) :
      ContDiffAt ℝ ∞ (fun y : ℝ × Point => (weaken (γ y.1),y.2)) (τ,x) :=
    (((carry weaken).contDiff.contDiffAt).comp (τ,x) (hg' x))
  refine ⟨fun i j x => ?_,fun i j x => ?_,fun i j x => ?_,fun x => ?_,fun j x => ?_⟩
  · exact ((u.analytic_q hd x i j).contDiffAt (n := ∞)).comp (τ,x) (hg' x)
  · exact ((u.analytic_P hd x i j).contDiffAt (n := ∞)).comp (τ,x) (hg' x)
  · exact ((u.analytic_W hd x i j).contDiffAt (n := ∞)).comp (τ,x) (hg' x)
  · have hN := ((b.N_joint hd.relaxed x).contDiffAt (n := ∞)).comp (τ,x) (hc x)
    exact hN
  · exact ((u.cost_eval (b.cost.shift j) hd x).contDiffAt (n := ∞)).comp (τ,x) (hg' x)

#print axioms path_regular

end ADM.Quantum.TorusAtlas.Homogeneous
