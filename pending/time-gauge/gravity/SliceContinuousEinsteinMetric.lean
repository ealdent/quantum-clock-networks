import SliceContinuousEinsteinBase

/-! # Jointly smooth ambient metrics on the open strip -/
noncomputable section
namespace ADM.Slice.ContinuousMeter.EinsteinBand
open Filter Set Quantum
open scoped Topology ContDiff Matrix
open Quantum.TorusAtlas (Atlas Gauge Ball)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.TorusModuli (Hom)
open Quantum.Osgood (staticState)
open Quantum.Osgood.Static (history)
open Quantum.TorusAtlas.Homogeneous (RegularAt path_regular)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1600000

variable {s c a r t : ℝ} {u : Atlas s c} {e : Hom}

open TorusSpace (eval)
open TorusAtlas.Homogeneous (line_eq spatial_eq)
open TorusModuli (uniform uniform_scale matrix)

def familyMetric (b : Gauge u) (r : ℝ) : Metric :=
  Einstein.ambient b (history s (shape r))

def factor (s r t : ℝ) (i j : Fin 3) : ℝ :=
  Real.exp (2*(s+t)) * ((if i = j then 1 else 0) + r * matrix (shape 1) i j)

theorem scaled_metric (w : Window u a) (hr : |r| < a) (ht : |t| < a)
    (x : X) (i j : Fin 3) :
    atPoint (u.q (history s (shape r) t)) x i j = factor s r t i j := by
  have hd := (Osgood.Static.solution w (e:=shape r)
    (by rwa [shape_norm] : ‖shape r‖ < a).le t (abs_lt.mp ht)).1
  have hm : ADM.delta + u.X (history s (shape r) t) = ADM.delta + uniform (shape r) :=
    (u.metric _).symm.trans (Osgood.Static.metric hd)
  have hshape : shape r = r • shape 1 := by
    funext i
    simp [shape,Pi.single_apply]
  have hu : uniform (shape r) = r • uniform (shape 1) := by rw [hshape,uniform_scale]
  rw [u.physical_metric,hm,hu]
  simp only [atPoint,Matrix.of_apply,Pi.smul_apply,Pi.add_apply,map_smul,map_add,
    uniform,map_one,smul_eq_mul,mul_one]
  change Real.exp (2*(s+t)) * (eval x (ADM.delta i j) + _) = _
  simp [factor,ADM.delta,apply_ite]

theorem line_formula (w : Window u a) (b : Gauge u)
    (hr : |r| < a) {p : V} (ht : |p.1| < a) (v l : V) :
    familyMetric b r p v l =
      -(-4/c)^2 * v.1 * l.1 +
      ∑ i, v.2 i * ∑ j, factor s r p.1 i j * l.2 j := by
  have h := gauge b (Osgood.Static.solution w (e:=shape r)
    (by rwa [shape_norm] : ‖shape r‖ < a).le p.1 (abs_lt.mp ht)).1
  have hn : b.N (history s (shape r) p.1) = (-4/c:ℝ) • (1:TorusSpace.R) := h.1
  have hx : b.shift (history s (shape r) p.1) = 0 := h.2
  simp only [familyMetric,Einstein.ambient_apply,line_eq,spatial_eq,hn,hx,map_smul,
    map_one,smul_eq_mul,mul_one,Matrix.mulVec,dotProduct,Pi.add_apply,Pi.smul_apply,
    Pi.zero_apply,map_zero,mul_zero,add_zero,scaled_metric w hr ht]

private theorem smooth_linear {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ × V → V →L[ℝ] F} {p : ℝ × V}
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

theorem smooth_metric (w : Window u a) (b : Gauge u) {p : ℝ × V}
    (hr : |p.1| < a) (ht : |p.2.1| < a) :
    ContDiffAt ℝ ∞ (fun q : ℝ × V => familyMetric b q.1 q.2) p := by
  refine smooth_linear fun v => smooth_linear fun l => ?_
  let A := fun q : ℝ × V => -(-4/c)^2 * v.1 * l.1 +
      ∑ i, v.2 i * ∑ j, factor s q.1 q.2.1 i j * l.2 j
  have he : ContDiffAt ℝ ∞ A p := by
    unfold A factor
    fun_prop
  apply he.congr_of_eventuallyEq
  have h₁ : ∀ᶠ q : ℝ × V in 𝓝 p, |q.1| < a :=
    continuousAt_fst.abs.eventually (gt_mem_nhds hr)
  have h₂ : ∀ᶠ q : ℝ × V in 𝓝 p, |q.2.1| < a :=
    continuousAt_snd.fst.abs.eventually (gt_mem_nhds ht)
  filter_upwards [h₁,h₂] with q hq hq'
  exact line_formula w b hq hq' v l

#print axioms line_formula
#print axioms smooth_metric
end ADM.Slice.ContinuousMeter.EinsteinBand
