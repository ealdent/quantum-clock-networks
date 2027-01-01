import SplitLocalPulseBase

/-! # Energy offsets and return probabilities for the bounded exponential -/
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

omit [CompleteSpace H] in
private theorem exp_scalar (w : ℂ) :
    NormedSpace.exp ℝ (w • (1 : Slice.Pair.Op H)) =
      Complex.exp w • (1 : Slice.Pair.Op H) := by
  rw [NormedSpace.exp_eq_exp ℝ ℂ,Complex.exp_eq_exp_ℂ]
  simpa only [Algebra.algebraMap_eq_smul_one] using
    (NormedSpace.map_exp ℂ (algebraMap ℂ (Slice.Pair.Op H))
      (continuous_algebraMap _ _) w).symm

theorem kick_shift (A : Slice.Pair.Op H) (e t : ℝ) :
    Slice.kick t ((e:ℂ) • (1 : Slice.Pair.Op H) - A) =
      Complex.exp (Complex.I * t * e) • evolve A t := by
  have hc : Commute ((e:ℂ) • (1 : Slice.Pair.Op H)) (-A) :=
    (Commute.one_left _).smul_left _
  rw [sub_eq_add_neg,evolve,Slice.kick,Slice.kick,smul_add,
    NormedSpace.exp_add_of_commute ((hc.smul_left _).smul_right _),smul_smul,
    exp_scalar,smul_mul_assoc,one_mul]

omit [CompleteSpace H] in
theorem norm_phase {z : ℂ} (hz : ‖z‖ = 1) (x y : H) :
    ‖⟪x,z • y⟫_ℂ‖ = ‖⟪x,y⟫_ℂ‖ := by
  rw [inner_smul_right,norm_mul,hz,one_mul]

theorem return_shift (A : Slice.Pair.Op H) (e t : ℝ) (x y : H) :
    ‖⟪x,Slice.kick t ((e:ℂ) • (1 : Slice.Pair.Op H) - A) y⟫_ℂ‖ =
      ‖⟪x,evolve A t y⟫_ℂ‖ := by
  rw [kick_shift,ContinuousLinearMap.smul_apply]
  apply norm_phase
  rw [Complex.norm_exp]
  simp

omit [CompleteSpace H] in
theorem evolve_scale (A : Slice.Pair.Op H) (a t : ℝ) :
    evolve ((a:ℂ) • A) t = evolve A (t*a) := by
  rw [evolve_exp,evolve_exp,smul_smul,Complex.ofReal_mul,mul_assoc]

#print axioms kick_shift
#print axioms norm_phase
#print axioms return_shift
#print axioms evolve_scale
end ADM.Split.LocalPulse
