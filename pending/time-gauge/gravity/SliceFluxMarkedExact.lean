import SliceFluxMarkedInverse
import SliceFluxMarkedPush

/-! # Exact scalar and vector transport along a genuine curve of torus diffeomorphisms -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum

set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}

/-- Inverse pullback by x ↦ x + s V(x). -/
def pushScalar (V : Vec R) (N : R) (s : ℝ) : R :=
  ⟨fun x => eval (mark (undo V s) x) N,
    (smooth N).comp (DiffJet.Three.lift_smooth _),by
      intro i x
      simp only [mark,DiffJet.Three.lift_period]
      exact periodic _ i _⟩

/-- The vector pushforward includes the spatial Jacobian before composition
with the inverse. This equality will hold for the original marked coordinates. -/
def pushVector (V Y : Vec R) (s : ℝ) : Vec R :=
  fun i => pushScalar V (Y i + s • adv Y (V i)) s

theorem push_regular (V : Vec R) {f : ℝ → R} (hf : Regular f) :
    Regular (fun s => pushScalar V (f s) s) := by
  intro x
  have hp : ContDiffAt ℝ ∞ (fun p : Joint => (p.1,mark (undo V p.1) p.2)) ((0:ℝ),x) :=
    contDiffAt_fst.prodMk (smooth_undo V x)
  exact (hf (mark (undo V 0) x)).comp ((0:ℝ),x) hp

theorem adv_smul (V : Vec R) (s : ℝ) (f : R) :
    adv V (s • f) = s • adv V f := by
  have he (i : I) : chart.d i (s • f) = s • chart.d i f :=
    (chart.d i).toLinearMap.map_smul s f
  simp only [adv,he,Finset.smul_sum,mul_smul_comm]

theorem exact_push (V : Vec R) (N : R) (Y : Vec R) :
    Push (fun s => s • V) N Y (pushScalar V N) (pushVector V Y) := by
  refine ⟨push_regular V (.fixed N),fun _ => push_regular V (.line _ _),?_,?_⟩
  · filter_upwards [undo_inverse V] with s hs
    intro x
    change eval (mark (undo V s) (mark (s • V) x)) N = _
    exact congrArg (fun y => eval y N) (congrFun hs.left x)
  filter_upwards [undo_inverse V] with s hs
  intro x
  funext i
  have he : mark (undo V s) (mark (s • V) x) = x := congrFun hs.left x
  change eval (mark (undo V s) (mark (s • V) x)) (Y i + s • adv Y (V i)) = _
  rw [he,mark_jacobian,Pi.smul_apply,adv_smul]

theorem exact_tangent (T W W' M N : R) (X Y : Vec R) :
    MarkedTangent T W W' M N X Y (deformHeight T W M) (deformScale T W W' M)
      (pushScalar (velocity T W M X) N) (pushVector (velocity T W M X) Y) :=
  (exact_push _ _ _).tangent (line_motion _)
    (by rw [deformHeight,_root_.zero_smul,add_zero])
    (by rw [deformScale,_root_.zero_smul,add_zero])
    (.line _ _) (.line _ _)

#print axioms push_regular
#print axioms exact_push
#print axioms exact_tangent
end ADM.Slice.GraphFlux.ProperNormal
