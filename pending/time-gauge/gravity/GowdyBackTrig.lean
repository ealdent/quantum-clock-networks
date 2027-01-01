import GowdyBackMean

/-! # Real circle Fourier orthogonality with arbitrary phases -/
noncomputable section
namespace ADM.Gowdy.Back
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff
set_option maxHeartbeats 1000000

def harmonic (m : ℕ) (θ a x : ℝ) := a * Real.cos ((m:ℝ)*x+θ)

private theorem cosine_zero {k θ : ℝ} (hk : k ≠ 0)
    (hp : Real.sin (k*period+θ) = Real.sin θ) :
    (∫ x in (0:ℝ)..period, Real.cos (k*x+θ)) = 0 := by
  have hd (x : ℝ) : HasDerivAt (fun y => Real.sin (k*y+θ) / k) (Real.cos (k*x+θ)) x := by
    convert ((((hasDerivAt_id' x).const_mul k).add_const θ).sin.div_const k) using 1
    field_simp
  have hc : Continuous (fun x => Real.cos (k*x+θ)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _),hp,mul_zero,zero_add,sub_self]

theorem harmonic_integral {m : ℕ} (hm : 0 < m) (θ a : ℝ) :
    (∫ x in (0:ℝ)..period, harmonic m θ a x) = 0 := by
  unfold harmonic
  rw [intervalIntegral.integral_const_mul, cosine_zero (by exact_mod_cast hm.ne'),mul_zero]
  rw [add_comm]
  exact Real.sin_add_nat_mul_two_pi _ _

private theorem prod_formula (k l : ℕ) (α β a b : ℝ) :
    (∫ x in (0:ℝ)..period, harmonic k α a x * harmonic l β b x) =
    (a*b/2) * ((∫ x in (0:ℝ)..period, Real.cos (((k:ℝ)-l)*x+(α-β))) +
      ∫ x in (0:ℝ)..period, Real.cos (((k:ℝ)+l)*x+(α+β))) := by
  have c (m θ : ℝ) : Continuous (fun x => Real.cos (m*x+θ)) := by fun_prop
  rw [← intervalIntegral.integral_add ((c _ _).intervalIntegrable _ _) ((c _ _).intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [harmonic]
  rw [show ((k:ℝ)-l)*x+(α-β) = ((k:ℝ)*x+α)-((l:ℝ)*x+β) by ring,
    show ((k:ℝ)+l)*x+(α+β) = ((k:ℝ)*x+α)+((l:ℝ)*x+β) by ring,Real.cos_sub,Real.cos_add ((k:ℝ)*x+α) ((l:ℝ)*x+β)]
  ring

theorem harmonic_orthogonal {k l : ℕ} (hne : k ≠ l) (α β a b : ℝ) :
    (∫ x in (0:ℝ)..period, harmonic k α a x * harmonic l β b x) = 0 := by
  have hm : (k:ℝ)-l ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hp : (k:ℝ)+l ≠ 0 := by exact_mod_cast (show k+l ≠ 0 by omega)
  have e : Real.sin (((k:ℝ)-l)*period+(α-β)) = Real.sin (α-β) := by
    rw [show ((k:ℝ)-l)*period+(α-β) = ((α-β) + (k:ℝ)*period) - (l:ℝ)*period by ring,
      Real.sin_sub_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have d : Real.sin (((k:ℝ)+l)*period+(α+β)) = Real.sin (α+β) := by
    rw [show ((k:ℝ)+l)*period+(α+β) = ((α+β) + (k:ℝ)*period) + (l:ℝ)*period by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  rw [prod_formula,cosine_zero hm e,cosine_zero hp d,add_zero,mul_zero]

theorem harmonic_same {k : ℕ} (hk : 0 < k) (α β : ℝ) :
    (∫ x in (0:ℝ)..period, harmonic k α (Real.sqrt Real.pi)⁻¹ x *
      harmonic k β (Real.sqrt Real.pi)⁻¹ x) = Real.cos (α-β) := by
  have hp : (k:ℝ)+k ≠ 0 := by positivity
  have d : Real.sin (((k:ℝ)+k)*period+(α+β)) = Real.sin (α+β) := by
    rw [show ((k:ℝ)+k)*period+(α+β) = ((α+β) + (k:ℝ)*period) + (k:ℝ)*period by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  rw [prod_formula,cosine_zero hp d, add_zero,sub_self]
  simp only [zero_mul,zero_add,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    ← sq,inv_pow,Real.sq_sqrt Real.pi_pos.le,period]
  field_simp [Real.pi_ne_zero]

theorem harmonic_constant :
    (∫ x in (0:ℝ)..period, harmonic 0 0 (Real.sqrt period)⁻¹ x *
      harmonic 0 0 (Real.sqrt period)⁻¹ x) = 1 := by
  have hp : 0 < period := mul_pos (by norm_num) Real.pi_pos
  simp only [harmonic,Nat.cast_zero,zero_mul,add_zero,Real.cos_zero,mul_one,← sq,inv_pow,
    Real.sq_sqrt hp.le,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_inv_cancel₀ hp.ne']

#print axioms harmonic_orthogonal
#print axioms harmonic_same
#print axioms harmonic_constant
end ADM.Gowdy.Back
