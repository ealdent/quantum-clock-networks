import ModularTime.AllRays

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

variable (p q : Coordinate)

def inverse (p q : Coordinate) := (dot (wave p) (wave q))⁻¹

theorem gram : dot (wave p) (wave q) =
    p.a * (q.a:ℂ) * (-1 / (conj (pole p) + pole q)) := by
  have h : (conj (pole p) + pole q).re < 0 := by
    rw [Complex.add_re,Complex.conj_re,damp,damp]
    linarith [sq_pos_of_pos p.pos,sq_pos_of_pos q.pos]
  have r := integral_exp_mul_complex_Ioi h 0
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero] at r
  rw [← r,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [wave,wave,map_mul,Complex.conj_ofReal,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
    add_mul,Complex.exp_add]
  ring

theorem slope_form : inverse p q =
    -(conj (pole p) + pole q) / (p.a * (q.a:ℂ)) := by
  rw [inverse,gram,mul_inv_rev,inv_div]
  ring

theorem width : (inverse p q).re = (p.a^2+q.a^2)/(2*p.a*q.a) := by
  rw [slope_form,← Complex.ofReal_mul,Complex.div_ofReal_re,
    Complex.neg_re,Complex.add_re,Complex.conj_re,damp,damp]
  ring

theorem elapsed : (inverse p q).im = (q.t-p.t)/(p.a*q.a) := by
  rw [slope_form,← Complex.ofReal_mul,Complex.div_ofReal_im,Complex.neg_im,Complex.add_im,Complex.conj_im]
  simp [pole,pow_two]
  ring

theorem equal_scale : (inverse p q).re = 1 ↔ p.a = q.a := by
  have h := p.pos
  have v := q.pos
  rw [width,div_eq_iff (by positivity),one_mul]
  constructor
  · intro m
    nlinarith [sq_nonneg (p.a-q.a)]
  intro m
  rw [m]
  ring

theorem unique {p q : Coordinate} (h : wave p =ᵐ[line] wave q) :
    p = q := by
  have d : inverse p p = inverse p q := by
    unfold inverse dot
    congr 1
    apply integral_congr_ae
    filter_upwards [h] with x k
    rw [k]
  have a := (equal_scale p q).mp (by rw [← d]; exact (equal_scale _ _).mpr rfl)
  have e := congrArg Complex.im d
  rw [elapsed,elapsed,sub_self,zero_div] at e
  have b := mul_pos p.pos q.pos
  have w := (div_eq_zero_iff.mp e.symm).resolve_right b.ne'
  cases p
  cases q
  simp only at a w
  congr 1
  exact (sub_eq_zero.mp w).symm

end ModularTime.RayModel
end
