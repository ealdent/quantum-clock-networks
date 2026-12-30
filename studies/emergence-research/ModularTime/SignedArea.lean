import ModularTime.TwoArea

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

open Matrix

def three (s t u : ℝ) :=
  ((transfer (t-s))*(transfer (u-t))*(transfer (s-u))).det

theorem det_three (s t u : ℝ) :
    three s t u = (parameter (2*(t-s)/3) / parameter (t-s)^4) *
      (parameter (2*(u-t)/3) / parameter (u-t)^4) *
      (parameter (2*(s-u)/3) / parameter (s-u)^4) := by
  rw [three,Matrix.det_mul,Matrix.det_mul,area,area,area]

theorem three_shift (b s t u : ℝ) : three (b+s) (b+t) (b+u) = three s t u := by
  simp only [three,add_sub_add_left_eq_sub]

theorem pos_one : three 0 1 2 = -(19:ℂ)/90000 - 203/33750 * Complex.I := by
  rw [det_three]
  have a := nonzero (1-0)
  have b := nonzero (2-1)
  have c := nonzero (0-2)
  field_simp
  unfold parameter
  push_cast
  ring_nf
  norm_num
  simp only [Complex.I_pow_eq_pow_mod 5,
    Complex.I_pow_eq_pow_mod 6,
    Complex.I_pow_eq_pow_mod 7,
    Complex.I_pow_eq_pow_mod 8,
    Complex.I_pow_eq_pow_mod 9,
    Complex.I_pow_eq_pow_mod 10,
    Complex.I_pow_eq_pow_mod 11,
    Complex.I_pow_eq_pow_mod 12,
    Complex.I_pow_eq_pow_mod 13]
  norm_num
  ring

theorem reflect (s t u : ℝ) : three (-s) (-t) (-u) = conj (three s t u) := by
  have p (x : ℝ) : parameter (-x) = conj (parameter x) := by
    rw [parameter,parameter,map_add,map_one,map_mul,Complex.conj_I,Complex.conj_ofReal,
      Complex.ofReal_neg,neg_mul,mul_neg]
  simp only [det_three,map_mul,map_div₀,map_pow,← p]
  have r (x y : ℝ) : -x - -y = -(x-y) := by ring
  simp only [r,mul_neg,neg_div]

theorem orientation : three 0 (-1) (-2) ≠ three 0 1 2 := by
  have g := reflect 0 1 2
  rw [neg_zero,pos_one] at g
  rw [pos_one,g]
  intro h
  have k := congrArg Complex.im h
  simp only [Complex.conj_im] at k
  norm_num at k

end ModularTime.RayModel
end
