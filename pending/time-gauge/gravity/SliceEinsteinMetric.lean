import SliceLorentz
import SliceDeform
import TorusHomogeneousSpacetime

/-! # The actual spacetime line element as the ambient metric on immersion jets -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1300000

/-- A horizontal immersed slice in the covering coordinates of the torus. -/
def horizontal (t : ℝ) : Surface := fun x => (t,x)

theorem horizontal_smooth (t : ℝ) : ContDiff ℝ ∞ (horizontal t) :=
  contDiff_const.prodMk contDiff_id

theorem horizontal_apply (t : ℝ) (x : X) : horizontal t x = (t,x) := rfl

theorem horizontal_space (t : ℝ) (x v : X) : fderiv ℝ (horizontal t) x v = (0,v) := by
  change fderiv ℝ (fun y : X => (t,id y)) x v = (0,v)
  rw [((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x)).fderiv]
  rfl

theorem horizontal_time (t : ℝ) (x : X) :
    HasDerivAt (fun r => horizontal r x) (1,0) t :=
  (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)

namespace Einstein
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Homogeneous (RegularAt axisTime)
open TorusSpace (eval)
variable {s c ε t : ℝ} {u : Atlas s c} {b : Gauge u} {γ : ℝ → Quantum.TorusAtlas.State}

/-- Same bilinear form as the metric used to compute spacetime curvature.
    In finite dimension both linear slots are continuous. -/
def ambient (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State) : Metric := fun p =>
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (Quantum.TorusAtlas.Homogeneous.line b (γ p.1) p.2))

theorem ambient_apply (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State) (p v w : V) :
    ambient b γ p v w = Quantum.TorusAtlas.Homogeneous.line b (γ p.1) p.2 v w := rfl

theorem ambient_sym (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State) (p v w : V) :
    ambient b γ p v w = ambient b γ p w v :=
  Quantum.TorusAtlas.Homogeneous.symmetric b _ _ v w

/-- Promote smoothness of the scalar coefficients to smoothness in operator norm. -/
private theorem smooth_linear {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : V → V →L[ℝ] F} {p : V}
    (h : ∀ v, ContDiffAt ℝ ∞ (fun y => A y v) p) : ContDiffAt ℝ ∞ A p := by
  let e := Module.finBasis ℝ V
  let C (i : Fin (Module.finrank ℝ V)) :=
    ContinuousLinearMap.smulRightL ℝ V F (LinearMap.toContinuousLinearMap (e.coord i))
  have he : A = fun y => ∑ i, C i (A y (e i)) := by
    funext y
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.sum_apply]
    change A y v = ∑ i, e.repr v i • A y (e i)
    simp only [← map_smul,← map_sum,e.sum_repr]
  rw [he]
  exact ContDiffAt.sum fun i _ => (C i).contDiff.contDiffAt.comp p (h (e i))

theorem ambient_smooth (h : RegularAt b γ t) (x : X) :
    ContDiffAt ℝ ∞ (ambient b γ) (t,x) :=
  smooth_linear fun v => smooth_linear fun w =>
    Quantum.TorusAtlas.Homogeneous.line_smooth h v w x

def events (ε : ℝ) : Set V := {p | p.1 ∈ Ioo (-ε) ε}

theorem events_open (ε : ℝ) : IsOpen (events ε) := isOpen_Ioo.preimage continuous_fst

theorem ambient_on (hr : ∀ t ∈ Ioo (-ε) ε, RegularAt b γ t) :
    ContDiffOn ℝ ∞ (ambient b γ) (events ε) := by
  rintro ⟨t,x⟩ ht
  exact (ambient_smooth (hr t ht) x).contDiffWithinAt

/-- The coordinate-time vector chooses orientation even in the presence of shift. -/
def frame (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State) (ε : ℝ)
    (hr : ∀ t ∈ Ioo (-ε) ε, RegularAt b γ t) : Frame :=
  Lorentz.frame (ambient b γ) (events ε) (1,0) (events_open ε) (ambient_on hr)
    (fun p _ => ambient_sym b γ p)

theorem ambient_periodic (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State)
    (t : ℝ) (x : X) (i : I) :
    ambient b γ (t,x + (2*Real.pi) • TorusSpace.axis i) = ambient b γ (t,x) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change Quantum.TorusAtlas.Homogeneous.line b (γ t) _ v w =
    Quantum.TorusAtlas.Homogeneous.line b (γ t) _ v w
  rw [Quantum.TorusAtlas.Homogeneous.line_periodic]

#print axioms horizontal_space
#print axioms ambient_smooth
#print axioms frame
#print axioms ambient_periodic

end Einstein
end ADM.Slice
