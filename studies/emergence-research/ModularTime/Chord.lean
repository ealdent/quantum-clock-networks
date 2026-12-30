import ModularTime.Unwrap
import ModularTime.TwoRates
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A global chord estimate for a phase split. -/
namespace ModularTime.Split
open Real Finset Set MeasureTheory Returns Unwrap
open scoped ComplexConjugate
noncomputable section

theorem dphase (x t : ℝ) : HasDerivAt (fun u => phase (x*u))
    (phase (x*t) * (x * Complex.I)) t := by
  simpa [phase] using
    ((((hasDerivAt_id' t).const_mul x).ofReal_comp.mul_const Complex.I).cexp)

theorem short (x : ℝ) : ‖phase x - 1‖ ≤ |x| := by
  let g := fun t : ℝ => phase (x*t) * (x * Complex.I)
  have c : Continuous g := by unfold g phase;fun_prop
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun t _ => dphase x t) (c.intervalIntegrable 0 1)
  have r := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (C := |x|) (f := g) (fun t _ => by simp [g,modulus])
  rw [e] at r
  simpa [phase] using r

theorem bend (x : ℝ) : ‖phase x - 1 - x * Complex.I‖ ≤ x^2/2 := by
  let g := fun t : ℝ => (phase (x*t)-1) * (x * Complex.I)
  have c : Continuous g := by unfold g phase;fun_prop
  have d (t : ℝ) : HasDerivAt (fun u : ℝ => phase (x*u)-1-u*(x*Complex.I)) (g t) t := by
    convert ((dphase x t).sub_const 1).sub
      ((hasDerivAt_id' t).ofReal_comp.mul_const (x*Complex.I)) using 1
    simp [g,sub_mul]
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => d t) (c.intervalIntegrable 0 1)
  have b : Continuous (fun t : ℝ => x^2*t) := by fun_prop
  have h (t : ℝ) (u : t ∈ Ioc (0:ℝ) 1) : ‖g t‖ ≤ x^2*t := by
    simp only [g,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_right (short _) (abs_nonneg _)).trans
    rw [abs_mul,abs_of_pos u.1,mul_right_comm,← sq,sq_abs]
  have p := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall h) (b.intervalIntegrable (μ := volume) 0 1)
  have w : (∫ t : ℝ in 0..1, x^2*t) = x^2/2 := by
    have r (t : ℝ) : HasDerivAt (fun t => x^2/2*t^2) (x^2*t) t := by
      simp only [sq]
      convert ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (x*x/2) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => r t) (b.intervalIntegrable (μ := volume) 0 1)]
    ring
  rw [e,w] at p
  simpa [phase] using p


theorem chord {q : ℝ} (l : 0 ≤ q) (u : q ≤ 1) (x : ℝ) :
    ‖1-q+q * phase x - phase (q*x)‖ ≤ q*(1-q)*x^2/2 := by
  let v := -q*x
  let w := (1-q)*x
  let D := fun t : ℝ => phase t-1-t*Complex.I
  have e : (1-q+q*phase x-phase (q*x)) =
      phase (q*x)*((1-q)*D v + q*D w) := by
    have a : phase (q*x)*phase v = 1 := by
      rw [← phase_add,show q*x+v = 0 by unfold v;ring]
      simp [phase]
    have b : phase (q*x)*phase w = phase x := by
      rw [← phase_add,show q*x+w=x by unfold w;ring]
    calc
      _ = (1-q)*(phase (q*x)*phase v) + q*(phase (q*x)*phase w) - phase (q*x) := by rw [a,b]; ring
      _ = _ := by unfold D v w;push_cast;ring
  rw [e,norm_mul,modulus,one_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg l,
    abs_of_nonneg (sub_nonneg.mpr u)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (bend v) (sub_nonneg.mpr u))
    (mul_le_mul_of_nonneg_left (bend w) l)).trans ?_
  unfold v w
  exact le_of_eq (by ring)

theorem blend {q : ℝ} (l : 0 ≤ q) (u : q ≤ 1) (x : ℝ) :
    ‖1-q+q * turn x - turn (q*x)‖ ≤ 2*π^2*q*(1-q)*x^2 := by
  unfold turn
  rw [show 2*π*(q*x)=q*(2*π*x) by ring]
  exact (chord l u _).trans_eq (by ring)

end
end ModularTime.Split
