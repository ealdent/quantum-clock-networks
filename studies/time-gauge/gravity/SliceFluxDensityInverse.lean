import SliceFluxMarkedExact

/-! # First jet of the inverse mark displacement -/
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

theorem pushScalar_zero (V : Vec R) (f : R) : pushScalar V f 0 = f :=
  (exact_push V f 0).lapse (line_motion V)

theorem pushScalar_jet (V : Vec R) (f : R) :
    JetVariation (pushScalar V f) (-(adv V f)) :=
  (exact_push V f 0).lapseJet (line_motion V)

theorem undo_zero (V : Vec R) : undo V 0 = 0 := by
  have he := (undo_inverse V).self_of_nhds.left
  rw [_root_.zero_smul] at he
  funext i
  apply eval_ext
  intro x
  have hp : mark (undo V 0) (mark 0 x) = x := congrFun he x
  rw [mark_zero] at hp
  rw [Pi.zero_apply,map_zero]
  exact add_eq_left.mp (show x i + eval x (undo V 0 i) = x i from congrFun hp i)

theorem undo_formula (V : Vec R) (i : I) :
    (fun s => undo V s i) =ᶠ[𝓝 0] fun s => -(s • pushScalar V (V i) s) := by
  filter_upwards [undo_inverse V] with s hs
  apply eval_ext
  intro x
  have he := congrFun (congrFun hs.right x) i
  change x i + eval x (undo V s i) + eval (mark (undo V s) x) (s • V i) = x i at he
  rw [add_assoc,map_smul] at he
  rw [map_neg,map_smul]
  exact eq_neg_of_add_eq_zero_left (add_eq_left.mp he)

theorem undo_regular (V : Vec R) (i : I) : Regular fun s => undo V s i := by
  intro x
  have h := (smooth_undo V x).sub contDiffAt_snd
  have e : (fun p : Joint => mark (undo V p.1) p.2 - p.2) =
      fun p => valueAt (undo V p.1) p.2 := by
    funext p
    exact add_sub_cancel_left _ _
  rw [e] at h
  exact contDiffAt_pi.mp h i

theorem undo_jet (V : Vec R) (i : I) :
    JetVariation (fun s => undo V s i) (-(V i)) := by
  have h := ((JetVariation.line 0 1).mul (pushScalar_jet V (V i))).neg
  simp only [zero_add,_root_.zero_smul,zero_mul,add_zero,pushScalar_zero,one_mul,
    smul_mul_assoc] at h
  exact h.congr (undo_formula V i).symm

#print axioms undo_zero
#print axioms undo_formula
#print axioms undo_regular
#print axioms undo_jet
end ADM.Slice.GraphFlux.ProperNormal
