import SliceWeylLine

/-! # A real interpolation path in a complex numerical range -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Thermal
open Set
open scoped InnerProductSpace ComplexConjugate
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace RangePath

/-- Choose the relative complex coefficient so the mixed term is real. -/
private theorem real_cross (p q : ℂ) :
    ∃ w : ℂ, w ≠ 0 ∧ ∃ r : ℝ, w*p + conj w*q = (r:ℂ) := by
  suffices hh : ∃ w : ℂ, w ≠ 0 ∧ (w*p + conj w*q).im = 0 by
    obtain ⟨w,hw,h⟩ := hh
    exact ⟨w,hw,_,by simpa only [h,Complex.ofReal_zero,zero_mul,add_zero] using
      (Complex.re_add_im (w*p + conj w*q)).symm⟩
  by_cases h : p.im + q.im = 0
  · exact ⟨1,one_ne_zero,by simpa using h⟩
  refine ⟨⟨q.re-p.re,p.im+q.im⟩,fun hz => h (congrArg Complex.im hz),?_⟩
  simp only [Complex.add_im,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

variable (A B : E →ₗ[ℂ] F) (z d : ℂ)

def Q (x y : E) : ℂ := (⟪A x,B y⟫_ℂ - z * ⟪x,y⟫_ℂ) / d

theorem scale (x y : E) (u v : ℂ) :
    Q A B z d (u • x) (v • y) = conj u * v * Q A B z d x y := by
  simp only [Q,map_smul,inner_smul_left,inner_smul_right]
  ring

private theorem diagonal (x : E) (u : ℝ) :
    Q A B z d ((u:ℂ) • x) ((u:ℂ) • x) = (u:ℂ)^2 * Q A B z d x x := by
  rw [scale,Complex.conj_ofReal,sq]

private theorem expand (x y : E) (u v : ℝ) :
    Q A B z d ((u:ℂ) • x + (v:ℂ) • y) ((u:ℂ) • x + (v:ℂ) • y) =
      (u:ℂ)^2 * Q A B z d x x + (u:ℂ)*v*(Q A B z d x y + Q A B z d y x) +
      (v:ℂ)^2 * Q A B z d y y := by
  simp only [Q,map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal]
  ring

private theorem balance (x y : E) {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : Q A B z d x x = (b:ℂ)) (hy : Q A B z d y y = -(a:ℂ))
    (hr : Q A B z d x y + Q A B z d y x = (r:ℂ)) :
    ∃ v : E, v ≠ 0 ∧ Q A B z d v v = 0 := by
  let f (t : ℝ) := (1-t)^2*b + (1-t)*t*r - t^2*a
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show (0:ℝ) ∈ Icc (f 1) (f 0) by simp [f,ha.le,hb.le])
  refine ⟨(((1-t:ℝ):ℂ) • x + (t:ℂ) • y),?_,?_⟩
  · intro h
    have he := eq_neg_of_add_eq_zero_left h
    have he' : Q A B z d (((1-t:ℝ):ℂ) • x) (((1-t:ℝ):ℂ) • x) =
        Q A B z d ((t:ℂ) • y) ((t:ℂ) • y) := by
      rw [he]; simp [Q]
    rw [diagonal,diagonal,hx,hy,← Complex.ofReal_pow,← Complex.ofReal_pow,
      ← Complex.ofReal_neg,← Complex.ofReal_mul,← Complex.ofReal_mul,
      Complex.ofReal_inj] at he'
    by_cases h₀ : t = 0
    · simp [h₀,hb.ne'] at he'
    have hneg := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h₀) (neg_lt_zero.mpr ha)
    exact hneg.not_ge (he' ▸ mul_nonneg (sq_nonneg _) hb.le)
  · rw [expand,hx,hy,hr]
    have hu := congrArg Complex.ofReal ht
    simp only [f,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow,
      Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_zero] at hu
    push_cast
    linear_combination hu

theorem zero {x y : E} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : Q A B z d x x = (b:ℂ)) (hy : Q A B z d y y = -(a:ℂ)) :
    ∃ v : E, v ≠ 0 ∧ Q A B z d v v = 0 := by
  obtain ⟨w,hw,r,hr⟩ := real_cross (Q A B z d x y) (Q A B z d y x)
  refine balance A B z d x (w • y) (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hw)) ha)
    hb hx ?_ (r:=r) ?_
  · rw [scale,hy,Complex.conj_mul',Complex.ofReal_mul,Complex.ofReal_pow,mul_neg]
  · simpa only [one_smul,scale,map_one,one_mul,mul_one] using
      show Q A B z d ((1:ℂ) • x) (w • y) + Q A B z d (w • y) ((1:ℂ) • x) = (r:ℂ) by
        rw [scale,scale,map_one,one_mul,mul_one,hr]

end RangePath
#print axioms RangePath.zero
end ADM.Slice.Tidal.Fock.Thermal
