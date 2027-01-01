import ExpandingStatic

/-! # The three polynomials are homogeneous before taking the limit -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

theorem scaled_volume (z : Q) (t : ℝ) :
    region.calculus.value (path z t) metric.v = Real.exp (2*t) * region.calculus.value z metric.v := by
  have e := finite_weight (4/3*t) (fixed z (Real.exp (-t) • phi z)) Half.pure_volume.toEigen
  rw [ofLabel_eval,ofLabel_eval,volume_geom,show (3/2:ℝ)*(4/3*t) = 2*t by ring] at e
  exact e

theorem scaled_curvature (z : Q) (t : ℝ) :
    region.calculus.value (path z t) Conformal.curvature =
      Real.exp (2/3*t) * region.calculus.value z Conformal.curvature := by
  have e := finite_weight (4/3*t) (fixed z 0) Half.pure_curvature.toEigen
  rw [ofLabel_eval,ofLabel_eval,show (1/2:ℝ)*(4/3*t) = 2/3*t by ring] at e
  have h : (g (path z t)).q = (g (rescale (4/3*t) (fixed z 0))).q := rfl
  rw [ricci_geom.metric h,free_value (show phi (rescale (4/3*t) (fixed z 0)) = 0 from rfl),
    e,← ricci_geom z 0,free_value (show phi (fixed z 0) = 0 from rfl),mul_neg]

theorem square_at (z : Q) :
    region.read z square = (sigma z * phi z)^2 := by
  rw [square,map_mul,read_v,map_pow,read_scalar,mul_pow,sigma_sq]

theorem scaled_square (z : Q) (t : ℝ) :
    region.calculus.value (path z t) square = region.calculus.value z square := by
  apply congrArg avg
  rw [square_at,square_at,path_channel]

theorem conjugate_mult (t d : ℝ) (a : L)
    (h : ∀ z, region.calculus.value (path z t) a = Real.exp d * region.calculus.value z a) :
    conj t (mult a) = ex d • mult a := by
  rw [conj_mult,ex,← show coeffOp (Real.exp d) a = (Real.exp d:ℂ) • mult a from rfl,← coeff_mult]
  apply mult_by_value
  intro z
  rw [pull_value,h,HJ.value_smul]

theorem conjugate_volume (t : ℝ) :
    conj t (mult metric.v) = ex (2*t) • mult metric.v :=
  conjugate_mult _ _ _ (fun z => scaled_volume z t)

theorem conjugate_ricci (t : ℝ) :
    conj t (mult Conformal.curvature) = ex (2/3*t) • mult Conformal.curvature :=
  conjugate_mult _ _ _ (fun z => scaled_curvature z t)

theorem conjugate_square (t : ℝ) :
    conj t (mult square) = mult square := by
  rw [conj_mult]
  apply mult_by_value
  intro z
  rw [pull_value,scaled_square]

theorem conjugate_tilt (t : ℝ) (k d : ℂ) (a : L) (A : Op)
    (h : conj t (mult a) = d • mult a) :
    conj t (tilt k a A) = tilt (k*d) a (conj t A) := by
  simp only [tilt,conj_add,conj_smul,conj_br,h,left_smul,right_smul]
  module

def frame (c a m : ℝ) (A : Op) : Op :=
  tilt (exponentH c m) square
    (tilt (Complex.I * (a:ℂ)) Conformal.curvature (tilt (Complex.I * (c:ℂ)) metric.v A))

theorem dressed_eq (t c a m : ℝ) (u : Interaction) (Λ : ℝ) (r : R) :
    dressed t c a m u Λ r = ex t • conj t (frame c a m (Half.halfH u Λ r)) := by
  have h : conj t (mult square) = (1:ℂ) • mult square := by rw [one_smul,conjugate_square]
  rw [frame,conjugate_tilt _ _ _ _ _ h,mul_one,conjugate_tilt _ _ _ _ _ (conjugate_ricci t),
    conjugate_tilt _ _ _ _ _ (conjugate_volume t),dressed,phaseNormal,volumeTilt,ricciTilt,
    scaled,tilt_smul,tilt_smul,tilt_smul]
  rfl

#print axioms scaled_volume
#print axioms scaled_curvature
#print axioms scaled_square
#print axioms conjugate_tilt
#print axioms dressed_eq

end ADM.Quantum.Response
