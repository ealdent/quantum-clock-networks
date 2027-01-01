import SplitCap

/-! # Norm estimates for the bounded Schrödinger exponential on one input -/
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

abbrev evolve (A : Slice.Pair.Op H) (t : ℝ) : Slice.Pair.Op H :=
  Slice.kick t (-A)

omit [CompleteSpace H] in
theorem evolve_exp (A : Slice.Pair.Op H) (t : ℝ) :
    evolve A t = NormedSpace.exp ℝ ((-Complex.I * (t:ℂ)) • A) := by
  rw [evolve,Slice.kick,neg_mul,neg_smul,smul_neg]

omit [CompleteSpace H] in
theorem evolve_zero (A : Slice.Pair.Op H) (x : H) : evolve A 0 x = x := by
  rw [evolve,Slice.GroupLaw.kick_zero,ContinuousLinearMap.one_apply]

theorem evolve_unitary (hA : IsSelfAdjoint A) (t : ℝ) :
    evolve A t ∈ unitary (Slice.Pair.Op H) :=
  Slice.kick_unitary t hA.neg

theorem evolve_norm (hA : IsSelfAdjoint A) (t : ℝ) (x : H) :
    ‖evolve A t x‖ = ‖x‖ :=
  Slice.kick_norm t hA.neg x

theorem evolve_deriv (A : Slice.Pair.Op H) (x : H) (s : ℝ) :
    HasDerivAt (fun r => evolve A r x) (-Complex.I • evolve A s (A x)) s := by
  have hd := ((ContinuousLinearMap.apply ℂ H x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    s (Slice.GroupLaw.phase_deriv (-A) s)
  simpa only [Function.comp_def,ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.apply_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,map_smul,map_neg,
    neg_smul,smul_neg] using hd

theorem evolve_continuous (A : Slice.Pair.Op H) (x : H) :
    Continuous (fun r => evolve A r x) :=
  continuous_iff_continuousAt.mpr fun s => (evolve_deriv A x s).continuousAt

theorem displacement (hA : IsSelfAdjoint A) (x : H) (t : ℝ) :
    ‖evolve A t x - x‖ ≤ |t| * ‖A x‖ := by
  have hc : Continuous (fun s => -Complex.I • evolve A s (A x)) :=
    continuous_const.smul (evolve_continuous A (A x))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t)
    (fun s _ => evolve_deriv A x s) (hc.intervalIntegrable _ _)
  rw [evolve_zero] at hi
  rw [←hi,mul_comm,show |t| = |t-0| by rw [sub_zero]]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => by
    rw [norm_smul,norm_neg,Complex.norm_I,one_mul,evolve_norm hA]

#print axioms evolve
#print axioms evolve_exp
#print axioms evolve_zero
#print axioms evolve_unitary
#print axioms evolve_norm
#print axioms evolve_deriv
#print axioms evolve_continuous
#print axioms displacement
end ADM.Split.LocalPulse
