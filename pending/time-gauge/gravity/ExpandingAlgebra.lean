import ExpandingHomogeneous
import ExpandingCovariance
import AntisymShift
import AntisymPhase
import HalfDefect

/-! # Dressed hypersurface-deformation commutators without truncating the ADM input -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

theorem Static.drag {a : L} (ha : Static a) (r s : R) :
    br (Calculus.D (Half.shiftBy metric.w r s)) (mult a) = 0 := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext z
  let X := Half.drag z r s
  have e (w : Wave) : (Calculus.D (Half.shiftBy metric.w r s) w).val z = (D X w).val z := by
    have h := Dust.shift_at _ z _ w (Half.drag_X r s z)
    rw [Dust.spatial_apply] at h
    change Complex.I * (Calculus.D (Half.shiftBy metric.w r s) w).val z =
      Complex.I * (D X w).val z at h
    exact mul_left_cancel₀ Complex.I_ne_zero h
  have h := LinearMap.congr_fun (ha X) p
  rw [br_apply,LinearMap.zero_apply,sub_eq_zero] at h
  rw [br_apply,Submodule.coe_sub,Pi.sub_apply,e,mult_apply,e,h,mult_apply,sub_self]
  rfl

theorem Static.tilt_D {a : L} (ha : Static a) (X : Vec R) (k : ℂ) (A : Op) :
    br (D X) (tilt k a A) = tilt k a (br (D X) A) := by
  simp only [tilt,right_add,right_smul,jacobi (D X) _ (mult a),ha X,left_zero,zero_add]

theorem normal_twice (u : Interaction) (Λ : ℝ) (r : R) :
    Twice (Half.halfH u Λ r) := by
  intro a b d
  rw [Half.halfH_base,left_add,br_mult,add_zero,Half.halfK_double,left_smul,br_mult,smul_zero]

theorem tilt_preserves (a : L) (k : ℂ) {A B : Op} {r s : R} (p : Twice A) (q : Twice B)
    (e : br A B = Complex.I • Calculus.D (Half.shiftBy metric.w r s)) (h : Static a) :
    br (tilt k a A) (tilt k a B) = Complex.I • Calculus.D (Half.shiftBy metric.w r s) := by
  rw [tilt_br _ _ _ _ p q,e]
  rw [e,left_smul,h.drag,smul_zero]

theorem frame_HH (c a m : ℝ) (u : Interaction) (Λ : ℝ) (r s : R) :
    br (frame c a m (Half.halfH u Λ r)) (frame c a m (Half.halfH u Λ s)) =
      Complex.I • Calculus.D (Half.shiftBy metric.w r s) := by
  have p := normal_twice u Λ r
  have q := normal_twice u Λ s
  have e := tilt_preserves metric.v (Complex.I*c) p q (Half.half_HH u Λ r s) D_volume_mult
  have b := tilt_preserves _ (Complex.I*a) (p.tilted _ _) (q.tilted _ _) e static_curvature
  exact tilt_preserves _ _ (Twice.tilted _ _ (p.tilted _ _))
    (Twice.tilted _ _ (q.tilted _ _)) b static_square

theorem dressed_HH (t c a m : ℝ) (u : Interaction) (Λ : ℝ) (r s : R) :
    br (dressed t c a m u Λ r) (dressed t c a m u Λ s) =
      ex (-4/3*t) • (Complex.I • Calculus.D (Half.shiftBy metric.w r s)) := by
  rw [dressed_eq,dressed_eq,left_smul,right_smul,← conj_br,frame_HH,conj_smul,
    Antisym.shift_conj,smul_comm Complex.I (ex _),smul_smul (ex t) (ex t),
    smul_smul (ex t * ex t) (ex _),ex_add,ex_add,show t+t + -10/3*t = -4/3*t by ring]

theorem dressed_DH (t c a m : ℝ) (u : Interaction) (Λ : ℝ) (X : Vec R) (r : R) :
    br (D X) (dressed t c a m u Λ r) =
      Complex.I • dressed t c a m u Λ (HalfFock.transport X r) := by
  have h : Static metric.v := D_volume_mult
  simp only [dressed,phaseNormal,ricciTilt,volumeTilt,Static.tilt_D static_square,
    Static.tilt_D static_curvature,Static.tilt_D h,Antisym.scaled_DH,tilt_smul]

#print axioms Static.drag
#print axioms Static.tilt_D
#print axioms normal_twice
#print axioms frame_HH
#print axioms dressed_HH
#print axioms dressed_DH

end ADM.Quantum.Response
