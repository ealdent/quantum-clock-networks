import TorusOsgoodHeisenberg
import TorusUncertaintySum

/-! # Passing geometric-mean estimates to arbitrary positive states -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Real
open TorusAtlas.Uncertainty (Expectation)
set_option maxHeartbeats 550000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]


theorem quadratic_bound {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ r : ℝ, r*z ≤ r^2*a + b) :
    |z| ≤ 2 * (Real.sqrt a * Real.sqrt b) := by
  have hz : z^2 ≤ 4*a*b := by
    by_cases h₀ : a = 0
    · have hz : z = 0 := by
        by_contra hn
        have e := h ((b+1)/z)
        rw [div_mul_cancel₀ _ hn,h₀,mul_zero] at e
        linarith
      simp [h₀,hz]
    have e := h (z/(2*a))
    have hp := ha.lt_of_ne (Ne.symm h₀)
    field_simp at e
    nlinarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb]
  exact hz.trans_eq (by ring)

theorem positive_bound (σ : Expectation E) (A B Z : E →L[ℂ] E)
    (ha : ∀ x, 0 ≤ expect A x) (hb : ∀ x, 0 ≤ expect B x)
    (h : ∀ x, |expect Z x| ≤ 2 * (Real.sqrt (expect A x) * Real.sqrt (expect B x))) :
    |σ.read Z| ≤ 2 * (Real.sqrt (σ.read A) * Real.sqrt (σ.read B)) := by
  apply quadratic_bound (σ.positive _ ha) (σ.positive _ hb)
  intro r
  have e : σ.read (r • Z) ≤ σ.read ((r^2) • A + B) := by
    apply σ.mono
    intro x
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,← Complex.coe_smul,
      inner_smul_right,inner_add_right,Complex.add_re,Complex.re_ofReal_mul]
    change r * expect Z x ≤ r^2 * expect A x + expect B x
    have l := ((le_abs_self (r * expect Z x)).trans_eq (abs_mul _ _)).trans
      (mul_le_mul_of_nonneg_left (h x) (abs_nonneg r))
    refine l.trans ?_
    have q := sq_nonneg (|r| * Real.sqrt (expect A x) - Real.sqrt (expect B x))
    rw [sub_sq,mul_pow,sq_abs,Real.sq_sqrt (ha x),Real.sq_sqrt (hb x)] at q
    linarith
  simpa only [map_smul,map_add,smul_eq_mul] using e

#print axioms positive_bound
end ADM.Quantum.Osgood
