import JetStatesProjection

/-! # Which cyclic metrics support the algebraic physical amplitude continuously? -/
noncomputable section
namespace ADM.Quantum.JetStates
open TorusSpace hiding field
open JetWard HalfFock.Moments MeasureTheory
open scoped InnerProductSpace NNReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1280000

variable {u : Interaction} {Λ : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (J : Cyclic u Λ →ₗ[ℂ] E)

/-- An atom in at least one measure with the prescribed moments. -/
def Atomic : Prop :=
  ∃ μ : Measure ℝ≥0, HasMoments μ ∧ IsProbabilityMeasure μ ∧ Represents J μ ∧ 0 < μ.real {0}

/-- Continuity relative to the seminorm induced by this realization. -/
def BoundedAmplitude : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖amplitude u Λ p‖ ≤ C * ‖J p‖

theorem bounded_iff_dominates :
    BoundedAmplitude J ↔ ∃ r : ℝ, 0 < r ∧ Dominates J r := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨((C+1)^2)⁻¹,by positivity,fun p => ?_⟩
    rw [inv_mul_le_iff₀ (by positivity : 0 < (C+1)^2),← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (h p).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · rintro ⟨r,hr,h⟩
    refine ⟨(Real.sqrt r)⁻¹,by positivity,fun p => ?_⟩
    rw [le_inv_mul_iff₀ (Real.sqrt_pos_of_pos hr)]
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt hr.le]
    exact h p

theorem bounded_iff (h : Kinematic J) : BoundedAmplitude J ↔ Atomic J := by
  rw [bounded_iff_dominates]
  constructor
  · rintro ⟨r,hr,hd⟩
    obtain ⟨μ,hm,hu,he,hb⟩ := (h.dominates_iff hr.le).mp hd
    exact ⟨μ,hm,hu,he,hr.trans_le hb⟩
  · rintro ⟨μ,hm,_,he,ha⟩
    exact ⟨_,ha,he.dominates hm⟩

variable [CompleteSpace E]

theorem atomic_iff (h : Kinematic J) : Atomic J ↔ 0 < weight J := by
  rw [← bounded_iff J h,bounded_iff_dominates]
  constructor
  · rintro ⟨r,hr,hd⟩
    exact hr.trans_le (weight_max J hd)
  · exact fun hw => ⟨_,hw,weight_dominates J⟩

theorem solution_iff_atomic (h : Kinematic J) (hd : DenseRange J) :
    (∃ v : E, v ≠ 0 ∧ ∀ N p, ⟪v,J (Hcyc u Λ N p)⟫_ℂ = 0) ↔ Atomic J := by
  rw [atomic_iff J h,weight,sq_pos_iff,norm_ne_zero_iff]
  constructor
  · rintro ⟨v,hv,hs⟩ he
    have hm := (mem_solutions_iff J v).mpr hs
    rw [solutions_eq J hd,he,Submodule.span_zero_singleton,Submodule.mem_bot] at hm
    exact hv hm
  · exact fun hn => ⟨_,hn,(mem_solutions_iff J _).mp (physical_mem J)⟩

/-- No cyclicity assumption is needed for a continuous extension. -/
theorem extension_iff (h : Kinematic J) :
    (∃ T : E →L[ℂ] ℂ, ∀ p, T (J p) = amplitude u Λ p) ↔ Atomic J := by
  constructor
  · rintro ⟨T,ht⟩
    exact (bounded_iff J h).mp ⟨‖T‖,norm_nonneg _,fun p => by rw [← ht]; exact T.le_opNorm _⟩
  · intro ha
    have hn : (weight J:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ((atomic_iff J h).mp ha).ne'
    refine ⟨(weight J:ℂ)⁻¹ • innerSL ℂ (physical J),fun p => ?_⟩
    change (weight J:ℂ)⁻¹ * ⟪physical J,J p⟫_ℂ = _
    rw [physical_pair,mul_comm (amplitude u Λ p),inv_mul_cancel_left₀ hn]

theorem realize_solution_iff (u : Interaction) (Λ : ℝ)
    {μ : Measure ℝ≥0} (hm : HasMoments μ) [IsProbabilityMeasure μ] :
    (∃ v : Half.Classification.sector hm, v ≠ 0 ∧
      ∀ N p, ⟪v,realize u Λ hm (Hcyc u Λ N p)⟫_ℂ = 0) ↔
    ∃ ν : Measure ℝ≥0, HasMoments ν ∧ IsProbabilityMeasure ν ∧
      (∀ n : ℕ, (∫ t : ℝ≥0, (t:ℝ)^n ∂μ) = ∫ t : ℝ≥0, (t:ℝ)^n ∂ν) ∧
      0 < ν.real {0} := by
  rw [solution_iff_atomic _ (realize_kinematic u Λ hm) (realize_dense u Λ hm)]
  have hr := realize_represents u Λ hm
  constructor
  · rintro ⟨ν,hn,hp,he,ha⟩
    exact ⟨ν,hn,hp,(hr.same_moments hm hn).mp he,ha⟩
  · rintro ⟨ν,hn,hp,he,ha⟩
    exact ⟨ν,hn,hp,(hr.same_moments hm hn).mpr he,ha⟩

#print axioms bounded_iff
#print axioms solution_iff_atomic
#print axioms extension_iff
#print axioms realize_solution_iff
end ADM.Quantum.JetStates
