import ModularTime.RayTriangle

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise

def cayley (z : ℂ) := (1-z)/(1+z)
def regulated (a t : ℝ) := (a:ℂ)/(2*(1-(a:ℂ)))+(t:ℂ)*Complex.I

variable {z w : ℂ} {a : ℝ}

theorem reciprocal_chart (e : 1+z ≠ 0) : 1+cayley z = 2/(1+z) := by
  rw [cayley];field_simp;ring

theorem turn_twice (e : 1+z ≠ 0) : cayley (cayley z) = z := by
  rw [cayley,reciprocal_chart e,cayley];field_simp;ring

theorem real_chart (e : 1+z ≠ 0) :
    2*(cayley z).re = 2 * gap z / ‖1+z‖^2 := by
  have g : 1+conj z ≠ 0 := by simpa using (map_ne_zero (conj : ℂ →+* ℂ)).mpr e
  apply Complex.ofReal_injective
  rw [← Complex.add_conj,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.ofReal_pow,← Complex.conj_mul',cayley,map_div₀,map_sub,map_add,map_one,show (gap z:ℂ) = 1 - conj z*z by simp [gap,Complex.conj_mul']]
  field_simp
  ring

theorem inside_chart (e : 0 < z.re) : ‖cayley z‖ < 1 := by
  have h : ‖1-z‖ < ‖1+z‖ := by
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.sub_re,
      Complex.add_im,Complex.sub_im,Complex.one_re,Complex.one_im]
    linarith
  rw [cayley,norm_div,div_lt_one ((norm_nonneg _).trans_lt h)]
  exact h

theorem positive_chart (b : ‖z‖ < 1) : 0 < (cayley z).re := by
  have d := norm_pos_iff.mpr (plus_one b)
  have h := gap_pos b
  linarith [real_chart (plus_one b),show 0 < 2*gap z/‖1+z‖^2 by positivity]

theorem setting (p : 0 < a) (q : a < 1) (t : ℝ) :
    ‖cayley (regulated a t)‖ < 1 ∧ cayley (cayley (regulated a t)) = regulated a t := by
  have g : 0 < (regulated a t).re := by
    rw [regulated,show (a:ℂ)/(2*(1-(a:ℂ))) = ↑(a/(2*(1-a))) by push_cast;rfl]
    rw [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]
    exact (div_pos p (mul_pos (show (0:ℝ) < 2 by norm_num) (sub_pos.mpr q)))
  refine ⟨inside_chart g,turn_twice ?_⟩
  intro r
  have e := congrArg Complex.re r
  simp at e
  linarith

end ModularTime.Comparison.Noise
end
