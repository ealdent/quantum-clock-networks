import SliceFamilyField

/-! # The induced spatial metric and its inverse for the translated frame family -/
noncomputable section
namespace ADM.Slice.Family
open Filter Set MeasureTheory Pair Shift
open scoped Topology ContDiff Matrix BoundedContinuousFunction
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion.Moving (Segment)
open Quantum (atPoint g)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1300000

variable {s c a T ε : ℝ} {u : Atlas s c} {γ : ℝ → Quantum.TorusAtlas.State}
variable (b : Gauge u) (q : Segment u a T ε γ) (hT : 0 < T) (t : ℝ) (x : X)

/-- The spatial Gram matrix before selection of a history parameter. -/
def spatialAt (d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (frames b q hT d).g (t,x) (tiltAxis (some i)) (tiltAxis (some j))

/-- Horizontal tangent vectors have zero time component, so neither lapse
nor shift contributes to this block. -/
theorem spatialAt_eq (d : ℝ) :
    spatialAt b q hT t x d = atPoint (u.q (γ (cut T (t+d)))) x := by
  ext i j
  change Einstein.ambient b γ (cut T (t+d),x) (0,Pi.single i 1) (0,Pi.single j 1) = _
  rw [Einstein.ambient_apply,Quantum.TorusAtlas.Homogeneous.line_eq]
  simp [Quantum.TorusAtlas.Homogeneous.spatial_eq,single_dotProduct]

theorem spatialAt_pos (d : ℝ) : (spatialAt b q hT t x d).PosDef := by
  rw [spatialAt_eq]
  exact Quantum.positive_definite (u.z _) x

theorem spatialAt_inv (d : ℝ) :
    (spatialAt b q hT t x d)⁻¹ = atPoint (g (u.z (γ (cut T (t+d))))).b x := by
  apply Matrix.inv_eq_right_inv
  rw [spatialAt_eq]
  ext i j
  have he := congrArg (TorusSpace.eval x)
    (congrFun (congrFun (g (u.z (γ (cut T (t+d))))).reverse i) j)
  simpa [Atlas.q,atPoint,Matrix.mul_apply,act,ADM.delta,Matrix.one_apply,apply_ite] using he

theorem spatialAt_up (d : ℝ) (l : Cov) :
    (frames b q hT d).up (jet (horizontal t) x) l =
      (spatialAt b q hT t x d)⁻¹ *ᵥ Einstein.components l := by
  change (Einstein.segmentFrame b q).up (atJet (cut T) d (jet (horizontal t) x)) l = _
  rw [atJet_horizontal,spatialAt_inv]
  exact Einstein.up_eq (Einstein.segment_regular b q) _ _ _

theorem spatialAt_cont : Continuous (spatialAt b q hT t x) := by
  refine continuous_matrix fun i j => ?_
  have hc : Continuous (fun d : ℝ => (d, ((t,x) : V))) := continuous_id.prodMk continuous_const
  have hg := (frames_g_smooth b q hT).continuous.comp hc
  exact (hg.clm_apply (continuous_const (y := tiltAxis (some i)))).clm_apply
    (continuous_const (y := tiltAxis (some j)))

theorem spatialAt_inv_cont : Continuous (fun d => (spatialAt b q hT t x d)⁻¹) := by
  rw [continuous_iff_continuousAt]
  intro d
  refine (continuousAt_matrix_inv _ ?_).comp (spatialAt_cont b q hT t x).continuousAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (spatialAt_pos b q hT t x d).det_pos.ne'

#print axioms spatialAt_eq
#print axioms spatialAt_pos
#print axioms spatialAt_inv
#print axioms spatialAt_up
#print axioms spatialAt_inv_cont
end ADM.Slice.Family
