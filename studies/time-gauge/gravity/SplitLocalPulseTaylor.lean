import SplitLocalPulseBase

/-! # A vector Taylor bound using only the second power on the chosen state -/
noncomputable section
namespace ADM.Split.LocalPulse
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 900000
set_option maxRecDepth 2600
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : Slice.Pair.Op H} {u : H} {b C D t : ℝ}

private theorem int_linear (a : ℝ) :
    (∫ s in (0:ℝ)..1, s * a) = a / 2 := by
  have hd (s : ℝ) : HasDerivAt (fun z : ℝ => z^2 * a / 2) (s*a) s := by
    refine ((((hasDerivAt_id' s).pow 2).mul_const a).div_const 2).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((continuous_id.mul continuous_const).intervalIntegrable _ _)]
  simp

theorem remainder (hA : IsSelfAdjoint A) (x : H) (t : ℝ) :
    ‖evolve A t x - x - t • (-Complex.I • A x)‖ ≤ t^2 * ‖A (A x)‖ / 2 := by
  let f := fun s : ℝ => evolve A (s*t) x - x - (s*t) • (-Complex.I • A x)
  let g := fun s : ℝ => t • (-Complex.I • (evolve A (s*t) (A x) - A x))
  have hd (s : ℝ) : HasDerivAt f (g s) s := by
    have hs := (hasDerivAt_id' s).mul_const t
    have h := (((evolve_deriv A x (s*t)).scomp s hs).sub_const x).sub
      (hs.smul_const (-Complex.I • A x))
    simpa only [f,g,Function.comp_def,one_mul,smul_sub] using h
  have hg : Continuous g :=
    continuous_const.smul (continuous_const.smul
      (((evolve_continuous A (A x)).comp (continuous_id.mul continuous_const)).sub continuous_const))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) (hg.intervalIntegrable 0 1)
  simp only [f,one_mul,zero_mul,evolve_zero,zero_smul,sub_self,sub_zero] at he
  rw [←he,←int_linear]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall fun s hs => ?_)
    ((continuous_id.mul continuous_const).intervalIntegrable _ _)
  unfold g
  rw [norm_smul,norm_smul,norm_neg,Complex.norm_I,one_mul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (displacement hA (A x) (s*t)) (abs_nonneg _)).trans_eq ?_
  rw [abs_mul,abs_of_pos hs.1,←mul_assoc,mul_left_comm,←sq,sq_abs,mul_assoc]

#print axioms remainder
end ADM.Split.LocalPulse
