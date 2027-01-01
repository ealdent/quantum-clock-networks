import GowdyHistoryTopology
import GowdyHistoryObservable
import TorusGravitonLocal
import TorusGravitonSampleFixed

/-! # Group averaging the clipped continuum with relative log scale as clock -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.History
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1300000

open ADM.Gowdy.History (Dynamics Kin tests)
open AntiWick.Infinite (End vacuum)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum rate)
open Sample (Hilbert)
variable {s c a r t h ε δ : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}


/-- Time is counted from the launch slice s of the geometric window. -/
def flow (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h : ℝ) :
    Dynamics Hilbert where
  U r t := (continuum (atPlanck β h) ρ w).evolve (rate (atPlanck β h) c) (s+r) (s+t)
  self r := TorusUnitary.Path.evolve_self _ _ _
  comp r t v := TorusUnitary.Path.cocycle _ _ _ _ _
  joint := by
    let d := continuum (atPlanck β h) ρ w
    have e : Continuous (fun p : ℝ × ℝ × Hilbert => (s+p.1,s+p.2.1)) :=
      (continuous_const.add continuous_fst).prodMk
        (continuous_const.add (continuous_fst.comp continuous_snd))
    exact ((d.U_joint (rate (atPlanck β h) c)).comp e).clm_apply
      (continuous_snd.comp continuous_snd)

theorem reference_cont (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h : ℝ) (B : End) : Continuous (fun t => (flow β ρ w h).atReference t B) := by
  let d := continuum (atPlanck β h) ρ w
  let κ := rate (atPlanck β h) c
  change Continuous (fun t => d.U κ (s+t) (s+0) * (B * d.U κ (s+0) (s+t)))
  exact ((d.U_reverse_continuous κ (s+0)).comp (continuous_const.add continuous_id)).mul
    (continuous_const.mul ((d.U_continuous κ (s+0)).comp (continuous_const.add continuous_id)))

/-- The physical class with the neutral vacuum at the launch slice. -/
def launch (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h : ℝ) :
    (flow β ρ w h).Reduced :=
  ((flow β ρ w h).read 0).symm vacuum

theorem launch_unit (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h : ℝ) : ‖launch β ρ w h‖ = 1 :=
  (LinearIsometryEquiv.norm_map _ _).trans AntiWick.Infinite.vacuum_unit

theorem read_launch (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h t : ℝ) : (flow β ρ w h).read t (launch β ρ w h) = state β ρ w h t := by
  rw [← (flow β ρ w h).read_transport 0 t,launch,LinearIsometryEquiv.apply_symm_apply]
  change (continuum (atPlanck β h) ρ w).evolve (rate (atPlanck β h) c) (s+0) (s+t) vacuum = _
  rw [add_zero]
  rfl

theorem state_invariant (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h d t : ℝ) :
    (flow β ρ w h).U (t-d) t (state β ρ w h (t-d)) = state β ρ w h t := by
  rw [← read_launch,← read_launch,Dynamics.read_invariant]

theorem group_average (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h : ℝ) (x y : tests Hilbert) :
    ⟪(flow β ρ w h).classOf x,(flow β ρ w h).classOf y⟫_ℂ =
      ∫ d : ℝ, ⟪x.val,(flow β ρ w h).W d y.val⟫_ℂ :=
  (flow β ρ w h).averaged_inner x y

theorem no_invariant (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h : ℝ) (x : Kin Hilbert) (hx : ∀ d, (flow β ρ w h).W d x = x) : x = 0 :=
  (flow β ρ w h).invariant_zero x hx

#print axioms reference_cont
#print axioms read_launch
#print axioms state_invariant
#print axioms group_average
#print axioms no_invariant

end ADM.Quantum.Osgood.Pair.History
