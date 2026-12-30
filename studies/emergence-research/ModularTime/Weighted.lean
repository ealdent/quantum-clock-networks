import ModularTime.Certificate

/-! A moment budget for an arbitrary probability measure. The weight
may reflect a polynomial, an exponential, or another energy cost. -/
namespace ModularTime.Moments
open Set Filter Topology Metric MeasureTheory
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {d : E} {G : F} {C ε M b θ : ℝ} {w : ℝ → ℝ}
  {A Q : F →L[ℝ] ℝ} {R : F →L[ℝ] E}
variable {U : ℝ → F}

def budget (w : ℝ → ℝ) (M : ℝ) (ν : Measure ℝ) :=
  Integrable w ν ∧ (∫ x, w x ∂ν) ≤ M

def test (R : F →L[ℝ] E) (A Q : F →L[ℝ] ℝ) (d : E) (C ε b θ : ℝ)
    (w : ℝ → ℝ) (U : ℝ → F) (x : ℝ) :=
  ‖R (U x)-A (U x) • d‖ ≤ C*(‖d‖^2 + Q (U x)/b)+ε*w x*(‖d‖+b*θ)

theorem weighted [CompleteSpace E] (h : Integrable U ν)
    (v : budget w M ν) (bp : 0 < b) (t : 0 ≤ θ) (e : 0 < ε)
    (seen : ∀ x, test R A Q d C ε b θ w U x) :
    ‖(R-A.smulRight d) (∫ x, U x ∂ν)‖ ≤ C*(‖d‖^2 + Q (∫ x, U x ∂ν)/b)+ε*M*(‖d‖+b*θ) := by
  let L := R-A.smulRight d
  have j := ((integrable_const (‖d‖^2)).add ((Q.integrable_comp h).div_const b)).const_mul C
  have k := (v.1.const_mul ε).mul_const (‖d‖+b*θ)
  have l := norm_integral_le_of_norm_le (f := fun x => L (U x)) (j.add k)
    (Eventually.of_forall seen)
  simp only [Pi.add_apply] at l j
  rw [L.integral_comp_comm h,integral_add j k,integral_const_mul,
    integral_add (integrable_const _) ((Q.integrable_comp h).div_const b),
    integral_div,Q.integral_comp_comm h,integral_const,measureReal_univ_eq_one,one_smul,
    integral_mul_const,integral_const_mul] at l
  exact l.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left v.2 e.le) (by positivity)))

theorem estimate [CompleteSpace E] (h : Integrable U ν)
    (v : budget w M ν) (bp : 0 < b) (bu : b ≤ 1) (t : 0 ≤ θ) (e : 0 < ε)
    (m : 0 < A G) (r : R G = 0) (q : Q G = 0) (c : 0 < C)
    (seen : ∀ x, test R A Q d C ε b θ w U x)
    (small : ‖d‖ ≤ 1) (localD : C*‖d‖ ≤ A G/4) (cost : ε*M ≤ A G/4) :
    ‖d‖ ≤ ((‖R‖+‖A‖+C*‖Q‖+A G)/(A G/2))*(‖(∫ x, U x ∂ν)-G‖/b+b*θ) := by
  let N := ∫ x, U x ∂ν
  let L := R - A.smulRight d
  have le := weighted h v bp t e seen
  have bt : ‖L (N-G)‖ ≤ (‖R‖+‖A‖)*‖N-G‖ := by
    change ‖R (N-G)-A (N-G) • d‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,add_mul]
    exact add_le_add (R.le_opNorm _)
      ((mul_le_of_le_one_right (norm_nonneg _) small).trans (A.le_opNorm _))
  have l : ‖L G‖ = A G * ‖d‖ := by simp [L,r,norm_smul,abs_of_pos m]
  have z : A G*‖d‖ ≤ C*(‖d‖^2 + Q N/b)+ε*M*(‖d‖+b*θ) + (‖R‖+‖A‖)*‖N-G‖ := by
    rw [← l,show L G=L N-L (N-G) by rw [map_sub,sub_sub_cancel]]
    exact (norm_sub_le _ _).trans (add_le_add le bt)
  have a : Q N/b ≤ ‖Q‖*(‖N-G‖/b) := by
    have f := Q.le_opNorm (N-G)
    rw [map_sub,q,sub_zero,Real.norm_eq_abs] at f
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((le_abs_self _).trans f) bp.le
  have y := le_div_self (norm_nonneg (N-G)) bp bu
  change ‖d‖ ≤ _ * (‖N-G‖/b+b*θ)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left a c.le, mul_le_mul_of_nonneg_right localD (norm_nonneg d),
    mul_le_mul_of_nonneg_right cost (by positivity : 0 ≤ ‖d‖+b*θ),
    mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ ‖R‖+‖A‖),
    show 0 ≤ (‖R‖+‖A‖+C*‖Q‖)*b*θ by positivity,show 0 ≤ A G*b*θ by positivity,
    show 0 ≤ A G*(‖N-G‖/b) by positivity]

end
end ModularTime.Moments
