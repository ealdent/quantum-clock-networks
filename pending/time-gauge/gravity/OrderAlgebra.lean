import OrderTail
import ADMLinearLapse

/-! # The full local deformation algebra in the volume and matter frame -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

structure Theory where
  u : Interaction
  Λ : ℝ
  κ : ℝ
  b : ℝ
  d : ℝ
  c : ℝ
  a : ℝ
  m : ℝ
  model : Model u κ b d
  branch : Branch Λ c
  wave : a*c = -4
  mass : κ = m^2 + rateH c^2

def Theory.op (B : Theory) (N : R) : Op := frame B.c B.a B.m (H B.u B.Λ N)

def Spatial (p : Wave) := ∀ X : Vec R, D X p = 0

theorem Theory.speed (B : Theory) : rateH B.c ≠ 0 := by
  have h := B.wave
  unfold rateH
  exact div_ne_zero (mul_ne_zero (by norm_num) (fun e => by rw [e] at h; norm_num at h))
    (by norm_num)

theorem shift_here (N M : R) (z : Q) (p : Wave) :
    (S N M p).val z = (D ((g z).metricShift N M) p).val z := by
  have h := Dust.shift_at (deform N M) z ((g z).metricShift N M) p (by rw [deform_X,tangent_X])
  rw [Dust.spatial_apply] at h
  change Complex.I * (S N M p).val z = Complex.I * (D _ p).val z at h
  exact mul_left_cancel₀ Complex.I_ne_zero h

theorem shift_vanish {p : Wave} (h : Spatial p) (N M : R) : S N M p = 0 := by
  apply Subtype.ext
  funext z
  rw [shift_here,h]

theorem shift_static {a : L} (h : Static a) (N M : R) :
    br (S N M) (mult a) = 0 := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext z
  have b := LinearMap.congr_fun (h ((g z).metricShift N M)) p
  rw [br_apply,LinearMap.zero_apply,sub_eq_zero] at b
  rw [br_apply,Submodule.coe_sub,Pi.sub_apply,shift_here,mult_apply,shift_here,b,mult_apply,sub_self]
  rfl

theorem proper_twice (u : Interaction) (Λ : ℝ) (N : R) : Twice (H u Λ N) := by
  intro a b d
  rw [H_base,left_add,br_mult,add_zero,gravK_third]

theorem keep_algebra (a : L) (k : ℂ) {A B : Op} {N M : R} (p : Twice A) (q : Twice B)
    (e : br A B = Complex.I • S N M) (h : Static a) :
    br (tilt k a A) (tilt k a B) = Complex.I • S N M := by
  rw [tilt_br _ _ _ _ p q,e]
  rw [e,left_smul,shift_static h,smul_zero]

theorem Theory.HH (B : Theory) (N M : R) :
    br (B.op N) (B.op M) = Complex.I • S N M := by
  have p := proper_twice B.u B.Λ N
  have q := proper_twice B.u B.Λ M
  have e := keep_algebra metric.v (Complex.I*B.c) p q (Quantum.HH B.u B.Λ N M) D_volume_mult
  have b := keep_algebra _ (Complex.I*B.a) (p.tilted _ _) (q.tilted _ _) e static_curvature
  exact keep_algebra _ _ (Twice.tilted _ _ (p.tilted _ _))
    (Twice.tilted _ _ (q.tilted _ _)) b static_square

theorem Theory.DH (B : Theory) (X : Vec R) (N : R) :
    br (D X) (B.op N) = Complex.I • B.op (chart.dir X N) := by
  have h : Static metric.v := D_volume_mult
  have e : br (D X) (H B.u B.Λ N) = Complex.I • H B.u B.Λ (chart.dir X N) :=
    Quantum.DH _ _ N X
  simp only [Theory.op,frame,Static.tilt_D static_square,Static.tilt_D static_curvature,
    Static.tilt_D h,e,tilt_smul]

#print axioms shift_here
#print axioms shift_vanish
#print axioms proper_twice
#print axioms Theory.HH
#print axioms Theory.DH
end Order

end ADM.Quantum.Response
