import ConformalNormalPure
import HJHessian
import DustHessian

/-! # A scalar Hessian test for strict ultralocality

Multiplying either scalar variation by a prescribed smearing gives
the same second variation of an ultralocal density. This test acts
on integrated equivalence classes, so it survives integration by parts.
-/
noncomputable section
namespace ADM.Quantum.Conformal
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000
open HJ NormalField

open Resonance

def scalarTest (z : Q) (f h : R) : Integrated →ₗ[ℝ] ℝ where
  toFun A := pairing (hessianAt z A (inc f)) (inc h) -
    pairing (hessianAt z A (inc (f*h))) (inc 1)
  map_add' A B := by
    simp only [map_add,LinearMap.add_apply]
    ring
  map_smul' c A := by
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem scalarTest_label (z : Q) (f h : R) (a : L) :
    scalarTest z f h (ofLabel a) =
      pairing (region.hess z a (inc f)) (inc h) -
        pairing (region.hess z a (inc (f*h))) (inc 1) := by
  change pairing (hessianAt z (ofLabel a) _) _ - pairing (hessianAt z (ofLabel a) _) _ = _
  rw [hessianAt_label]
  rfl

private theorem hess_linearChange (z : Q) (a : L) (v w : Fields J) :
    pairing (region.hess z a v) w = avg (region.velocity z (region.linearChange w a) v) := by
  have hp := (region.jet z (region.linearChange w a) v).base.average
  simp_rw [Region.read_change,Region.euler] at hp
  rw [Region.euler]
  exact (region.second_var z a v w).unique hp

theorem scalarTest_ultralocal (z : Q) (f h : R) {a : L} (ha : Ultralocal a) :
    scalarTest z f h (ofLabel a) = 0 := by
  have lin (r : R) : region.linearChange (inc r) a =
      region.constant r * region.linearChange (inc 1) a := by
    have e : inc r = Contact.fieldMult J r (inc 1) := by
      funext j
      cases j with
      | none => exact (mul_one r).symm
      | some p => exact (mul_zero r).symm
    apply region.extForm
    intro y
    rw [Region.read_change,map_mul,Region.read_const,Region.read_change,e,ha]
  rw [scalarTest_label,sub_eq_zero,hess_linearChange,hess_linearChange,lin h,
    Region.velocity_mul,Region.velocity_const,zero_mul,zero_add,Region.read_const,
    region.second_symm z (inc f) (inc 1),region.second_symm z (inc (f*h)) (inc 1),
    lin f,lin (f*h)]
  simp only [Region.velocity_mul,Region.velocity_const,Region.read_const,zero_mul,zero_add]
  congr 1
  ring

theorem curvature_read (z : Q) : region.read z curvature = (g z).v * (g z).ric := by
  have hq := metric_prolongation z 0
  have hb := (region.prolong z 0).inverse_j metric (g z) hq (read_b z)
  have hc := (region.prolong z 0).connection_j metric (g z)
    (both_sym _ (project_sym 0)) hq hb
  have h := (region.prolong z 0).pair_j metric.b (ricci region.space metric.G)
  rw [hb,Prolong.ricci_j,hc,ricci_variation _ _ (g z).torsion,jetPair_eq] at h
  rw [curvature,map_mul,read_v]
  exact congrArg ((g z).v * ·) (congrArg Prod.fst h)

theorem scalarTest_curvature (z : Q) (f h : R) :
    scalarTest z f h (ofLabel curvature) = 0 := by
  have e (y : Q) (k : R) : pairing (region.mom y curvature) (inc k) = 0 := by
    have j := region.first_var y curvature (inc k)
    have m (t : ℝ) : region.move y (inc k) t = Resonance.slice y (phi y + t • k) := by
      simpa only [slice_self] using slice_move y (phi y) k t
    have gs (s : R) : g (Resonance.slice y s) = g y := rfl
    simp_rw [m,curvature_read,gs] at j
    exact j.unique (hasDerivAt_const (0:ℝ) (avg ((g y).v * (g y).ric)))
  have d (b c : R) : pairing (region.hess z curvature (inc b)) (inc c) = 0 := by
    have j := region.second_var z curvature (inc b) (inc c)
    simp_rw [e] at j
    exact j.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  rw [scalarTest_label,d,d,sub_zero]

#print axioms scalarTest_label
#print axioms scalarTest_ultralocal
#print axioms curvature_read
#print axioms scalarTest_curvature
end ADM.Quantum.Conformal
