import ResponseKinetic
import RetardedProperPath

/-! # Separating the divergent spatial curvature from the decaying gradient -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

def curve (r : R) : L := -(Half.lapse r * Conformal.curvature)
def gradTerm (r : R) : L := (1/2:ℝ) • matter r

theorem spatial_split (r : R) : Half.subleading r = curve r + gradTerm r := by
  have h := congrArg ((1/2:ℝ) • ·) (free_split r)
  dsimp only at h
  rw [two_mul,← two_smul ℝ (Half.subleading r),smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul,
    smul_add] at h
  rw [h,geom,gradTerm,curve]
  apply region.extForm
  intro z
  simp only [map_add,map_smul,Retarded.read_neg,map_mul,map_ofNat]
  apply eval_ext
  intro x
  simp only [map_add,map_smul,map_neg,map_mul,map_ofNat,smul_eq_mul]
  ring

theorem fixed_curve (z : Q) (p r : R) :
    region.read (fixed z p) (curve r) = region.read z (curve r) := by
  have hn : region.read (fixed z p) Half.factor = region.read z Half.factor := fixed_nu _ _
  have hg : g (fixed z p) = g z := rfl
  simp only [curve,Retarded.read_neg,map_mul,Half.read_lapse,hn,Conformal.curvature_read,hg]

theorem fixed_gradient (z : Q) (s : ℝ) (r : R) :
    region.read (fixed z (s • phi z)) (gradTerm r) = s^2 • region.read z (gradTerm r) := by
  have hn (a : R) : region.read (fixed z a) Half.factor = region.read z Half.factor := fixed_nu _ _
  have h (p : R) : phi (fixed z p) = p := rfl
  have e (p a b : R) : energy (fixed z p) a b = energy z a b := rfl
  simp only [gradTerm,matter,map_smul,map_mul,Half.read_lapse,hn,read_energy,read_scalar,
    h,e,energy_left,energy_right]
  rw [smul_smul s,← pow_two,mul_smul_comm,smul_comm]

theorem fixed_free (z : Q) (s : ℝ) (r : R) :
    region.calculus.value (fixed z (s • phi z)) (Half.subleading r) =
    region.calculus.value z (curve r) + s^2 * region.calculus.value z (gradTerm r) := by
  rw [spatial_split,HJ.value_add]
  change avg (region.read (fixed z (s • phi z)) (curve r)) +
    avg (region.read (fixed z (s • phi z)) (gradTerm r)) = _
  rw [fixed_curve,fixed_gradient,map_smul,smul_eq_mul]
  rfl

theorem scale_free (z : Q) (r : R) (t : ℝ) :
    region.calculus.value (rescale (4/3*t) z) (Half.subleading r) =
      Real.exp (-1/3*t) * region.calculus.value z (Half.subleading r) := by
  have h := ((Half.pure_const r).mul Half.pure_factor).mul Half.pure_curvature
  have k := finite_weight (4/3*t) z h.toEigen
  rw [ofLabel_eval,ofLabel_eval,show ((0:ℝ) + -3/4+1/2)*(4/3*t) = -1/3*t by ring] at k
  exact k

#print axioms spatial_split
#print axioms fixed_curve
#print axioms fixed_gradient
#print axioms fixed_free
#print axioms scale_free

end ADM.Quantum.Response
