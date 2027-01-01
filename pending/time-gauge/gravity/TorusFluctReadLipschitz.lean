import TorusFluctReadDerivative

/-! # A Lipschitz constant for elapsed-shear recovery on a safe strip -/
noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter Set
open scoped Topology Uniformity ComplexConjugate
set_option maxHeartbeats 500000
variable {a T h t s ε δ : ℝ} {R : Family}

def recoverCap (δ : ℝ) := (4 * Real.sqrt 2) / (δ^3 * δ^3)

theorem recoverCap_pos (hδ : 0 < δ) : 0 < recoverCap δ := by unfold recoverCap; positivity

theorem cubic_diff (hx : |s| ≤ 1) (hy : |t| ≤ 1) : |s^3-t^3| ≤ 3 * |s-t| := by
  rw [show s^3-t^3 = (s^2+s*t+t^2)*(s-t) by ring,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hm := mul_le_mul hx hy (abs_nonneg t) zero_le_one
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_pow,abs_pow]
  linarith

theorem recover_lipschitz {x y : ℝ × ℝ} (hδ : 0 < δ) (hx : δ ≤ x.1) (hy : δ ≤ y.1)
    (px : |x.1| ≤ 1) (py : |y.1| ≤ 1) (qy : |y.2| ≤ 1) :
    |recover x - recover y| ≤ recoverCap δ * dist x y := by
  have ha := hδ.trans_le hx
  have hb := hδ.trans_le hy
  have hp : |x.1-y.1| ≤ dist x y := by
    rw [Prod.dist_eq,Real.dist_eq]
    exact le_max_left _ _
  have hq : |x.2-y.2| ≤ dist x y := by
    rw [Prod.dist_eq,← Real.dist_eq]
    exact le_max_right _ _
  have hb' : |y.1^3| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) py
  have he : |(x.2-y.2)*y.1^3 + y.2*(y.1^3-x.1^3)| ≤ 4*dist x y := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_sub_comm (y.1^3)]
    have hu := (mul_le_of_le_one_right (abs_nonneg (x.2-y.2)) hb').trans hq
    have hv := (mul_le_of_le_one_left (abs_nonneg (x.1^3-y.1^3)) qy).trans
      ((cubic_diff px py).trans (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 3)))
    linarith only [hu,hv]
  rw [show recover x - recover y =
      (Real.sqrt 2*((x.2-y.2)*y.1^3 + y.2*(y.1^3-x.1^3)))/(x.1^3*y.1^3)
      by unfold recover; field_simp; ring,
    abs_div,abs_of_pos (by positivity : 0 < x.1^3 * y.1^3),recoverCap,div_mul_eq_mul_div,
    abs_mul,abs_of_pos (by positivity : 0 < Real.sqrt 2)]
  refine div_le_div₀ (by positivity) ?_ (by positivity) (by gcongr)
  exact (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ Real.sqrt 2)).trans_eq (by ring)

theorem Approx.pair_cap (H : Approx a T R) (hh : 0 < h) (ht : |t| ≤ T) :
    |(readPair R h t).1| ≤ 1 ∧ |(readPair R h t).2| ≤ 1 :=
  ⟨(Complex.abs_re_le_norm _).trans (H.bound h hh 0 0 t ht),
    (Complex.abs_im_le_norm _).trans (H.bound h hh 0 1 t ht)⟩

#print axioms cubic_diff
#print axioms recover_lipschitz
#print axioms Approx.pair_cap

end ADM.Quantum.Osgood.Fluct
