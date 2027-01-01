import ShapeOrbit
import ShapeShear

/-! Finite covariance for every periodic shear amplitude and parameter,
with the trajectory and all its jet regularity derived from the shear. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

open Shear

theorem shear_tracks (p : Profile) (x : Point) (t : ℝ) :
    HasDerivAt (fun s => Shear.flow p (-s) x) (-vector (shearShift p) (Shear.flow p (-t) x)) t := by
  have e : vector (shearShift p) (Shear.flow p (-t) x) = p.g (x 2) • axis 0 := by
    funext i
    by_cases h : i = 0
    · simp [vector,shearShift,h,amplitude_eval,axis]
    · simp [vector,shearShift,axis,h,Ne.symm h]
  rw [e]
  simpa only [neg_mul,one_mul,neg_smul] using
    ((((hasDerivAt_id' t).neg.mul_const (p.g (x 2))).smul_const (axis 0)).const_add x)

theorem shear_fourth (p : Profile) (s : ℝ) (z : Q) :
    region.read (pull p s z) fourth = move p s (region.read z fourth) := by
  apply eval_ext
  intro x
  let y := Shear.flow p s x
  let f (t : ℝ) := eval (Shear.flow p (-t) y) (region.read (pull p t z) fourth)
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    simpa only [shear_div,map_zero,mul_zero,zero_mul] using
      (shear_generated p z t 1).fourth (shear_tracks p y t)
  have e := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) s 0
  simpa only [f,y,Shear.flow_add,add_neg_cancel,neg_zero,add_zero,Shear.flow_zero,
    pull_zero,move_eval] using e

theorem shear_regular (p : Profile) (s : ℝ) {z : Q} (hz : Regular z) :
    Regular (pull p s z) := by
  intro x
  rw [shear_fourth,move_eval]
  exact hz _

theorem shear_reference (p : Profile) (s : ℝ) {z : Q} (hz : Regular z) :
    reference (pull p s z) = move p s (reference z) := by
  apply eval_ext
  intro x
  have hy := shear_regular p s hz
  rw [move_eval,reference,reference,Two.root_at (root_pos hz),Two.root_at hz,
    Two.root_at (root_pos hy),Two.root_at hy,shear_fourth,move_eval]

theorem shear_clock (p : Profile) (s r : ℝ) {z : Q} (hz : Regular z) :
    clock r (pull p s z) = move p s (clock r z) := by
  apply eval_ext
  intro x
  rw [move_eval,clock_eval _ hz,clock_eval _ (shear_regular p s hz),
    pull_volume,shear_fourth,move_eval,move_eval]

theorem shear_normSq (p : Profile) (s : ℝ) {z : Q} (hz : Regular z) :
    normSq (pull p s z) = normSq z := by
  have hd (t : ℝ) : HasDerivAt (fun a => normSq (pull p a z)) 0 t := by
    let F := fun a => reference (pull p (t+a) z)
    have h : Variation F (Half.rate (1/2) (shearShift p) (F 0)) := by
      simpa only [F,add_zero] using
        (shear_generated p z t 1).transport_reference (shear_regular p t hz)
    have v : HasDerivAt (fun a => normSq (pull p (t+a) z)) 0 0 :=
      invariant_overlap _ h h
    rw [hasDerivAt_iff_tendsto_slope_zero] at v ⊢
    simpa only [zero_add,add_zero] using v
  have e := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) s 0
  simpa only [pull_zero] using e

theorem shear_mode (p : Profile) (s : ℝ) {z : Q} (hz : Regular z) :
    mode (pull p s z) = move p s (mode z) := by
  rw [mode,mode,shear_normSq p s hz,shear_reference p s hz,map_smul]

theorem shear_reading (p : Profile) (s : ℝ) {r : ℝ} (hr : r ≠ 0) {z : Q} (hz : Regular z) :
    reading r (pull p s z) = reading r z := by
  let c := -8*r/3
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hr) (by norm_num)
  have hd (t : ℝ) : HasDerivAt (fun a => reading r (pull p a z)) 0 t := by
    have h := (shear_generated p z t c).reading hc (shear_regular p t hz)
    simpa only [show rate c = r by unfold rate c; ring,weighted,mul_zero,map_zero,zero_div] using h
  have e := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) s 0
  simpa only [pull_zero] using e

#print axioms shear_fourth
#print axioms shear_clock
#print axioms shear_mode
#print axioms shear_reading
end ADM.Quantum.ShapeTime
