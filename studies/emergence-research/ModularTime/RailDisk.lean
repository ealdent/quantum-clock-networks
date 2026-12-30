import ModularTime.RailMoments

noncomputable section
namespace ModularTime.Transport
open Finset
variable {I R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

open scoped ComplexConjugate

def cross (K L : ℂ) := K.re*L.im-K.im*L.re
def dot (K L : ℂ) := K.re*L.re+K.im*L.im

theorem dot_expand (K u : ℂ) (a : ℝ) :
    ‖K+(a:ℂ)*u‖^2 = ‖K‖^2 + 2*a*dot K u+a^2*‖u‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,dot]
  ring

theorem invertible {K L w : ℂ} (d : cross K L≠0)
    (one : dot K w=0) (two : dot L w=0) : w=0 := by
  apply Complex.ext
  · rw [Complex.zero_re]
    apply (mul_eq_zero.mp (show cross K L*w.re=0 from ?_)).resolve_left d
    unfold dot at one two
    unfold cross
    linear_combination L.im*one-K.im*two
  · rw [Complex.zero_im]
    apply (mul_eq_zero.mp (show cross K L*w.im=0 from ?_)).resolve_left d
    unfold dot at one two
    unfold cross
    linear_combination K.re*two-L.re*one

theorem affine {K u v W : ℂ} {a : ℝ} (ak : dot K W=a) (nz : a≠0)
    (data : ‖K+(a:ℂ)*u‖^2=‖K+(a:ℂ)*v‖^2) :
    dot K (2*(u-v)+((‖u‖^2-‖v‖^2:ℝ):ℂ)*W)=0 := by
  rw [dot_expand,dot_expand] at data
  apply (mul_eq_zero.mp (show a*dot K _=0 from ?_)).resolve_left nz
  simp only [dot,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.re_ofNat,Complex.im_ofNat]
  unfold dot at data ak
  linear_combination data + a*(‖u‖^2-‖v‖^2)*ak

theorem disk {u v : ℂ} (hu : ‖u‖≤1) (hv : ‖v‖≤1) :
    |‖u‖^2-‖v‖^2| ≤ 2*‖u-v‖ := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (by linarith) (abs_norm_sub_norm_le u v) (abs_nonneg _) (by norm_num)

/-- Two affine magnitudes are enough on the closed disk whenever the
real inverse applied to the reference coefficients has norm below one. -/
theorem unique {K L u v W : ℂ} {a b : ℝ} (d : cross K L≠0)
    (ak : dot K W=a) (bl : dot L W=b) (ha : a≠0) (hb : b≠0)
    (hw : ‖W‖<1) (hu : ‖u‖≤1) (hv : ‖v‖≤1)
    (one : ‖K+(a:ℂ)*u‖^2=‖K+(a:ℂ)*v‖^2)
    (two : ‖L+(b:ℂ)*u‖^2=‖L+(b:ℂ)*v‖^2) : u=v := by
  have e := invertible d (affine ak ha one) (affine bl hb two)
  have n := congrArg norm (eq_neg_of_add_eq_zero_left e)
  rw [norm_neg,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat] at n
  by_contra h
  have p := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have t := mul_le_mul_of_nonneg_right (disk hu hv) (norm_nonneg W)
  nlinarith

end ModularTime.Transport

