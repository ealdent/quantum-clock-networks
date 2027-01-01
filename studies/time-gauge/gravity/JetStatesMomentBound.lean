import JetStatesCriterion

/-!
# Exact one-variable polynomial test for the Hilbert solution

This eliminates the search over alternative measures. Only the moments of a
single representing variance law enter the test.
-/
noncomputable section
namespace ADM.Quantum.JetStates
open TorusSpace hiding field
open JetWard HalfFock HalfFock.Moments HalfFock.Variance MeasureTheory Polynomial
open Half.Classification (moment_zero)
open scoped InnerProductSpace NNReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1280000

variable {u : Interaction} {Λ : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {J : Cyclic u Λ →ₗ[ℂ] E} {μ : Measure ℝ≥0}

def evalZero : ℂ[X] →ₗ[ℂ] ℂ where
  toFun q := q.eval 0
  map_add' p q := eval_add
  map_smul' c p := by rw [eval_smul,RingHom.id_apply]

theorem evalZero_square (q : ℂ[X]) :
    evalZero (square q) = ((‖q.eval 0‖^2:ℝ):ℂ) := by
  change ((q.map (starRingEnd ℂ))*q).eval 0 = _
  rw [eval_mul,eval_zero_map,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem evalZero_poly (p : P) : evalZero (poly p) = origin p := by
  have h := poly_sqrt p (t := 0) le_rfl
  rw [Complex.ofReal_zero,Real.sqrt_zero,moment_zero] at h
  exact h

theorem Represents.stieltjes (h : Represents J μ) (hm : HasMoments μ) (r : ℝ) :
    Dominates J r ↔ Stieltjes (average hm - (r:ℂ) • evalZero) := by
  rw [← HalfFock.Moments.positive_iff]
  have he (p : Cyclic u Λ) :
      Nonnegative (((average hm - (r:ℂ) • evalZero).comp poly)
        (adj (symbol u Λ p) * symbol u Λ p)) ↔
      r * ‖amplitude u Λ p‖^2 ≤ ‖J p‖^2 := by
    rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.smul_apply,evalZero_poly,
      origin_square,origin_symbol,smul_eq_mul]
    change Nonnegative (mixture hm _ - _) ↔ _
    rw [← (represents_iff hm).mp h p p,inner_self_eq_norm_sq_to_K]
    change Nonnegative ((‖J p‖:ℂ)^2 - (r:ℂ) * _) ↔ _
    rw [← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_sub]
    simp only [Nonnegative,Complex.ofReal_im,Complex.ofReal_re,true_and,sub_nonneg]
  constructor
  · intro hd q
    obtain ⟨p,rfl⟩ := symbol_onto u Λ q
    exact (he p).mpr (hd p)
  · intro hp p
    exact (he p).mp (hp _)

/-- Lower bound for the variance-polynomial Gram matrix at the origin. -/
def MomentBound (hm : HasMoments μ) (r : ℝ) : Prop :=
  ∀ q : ℂ[X], r * ‖q.eval 0‖^2 ≤ (average hm (square q)).re

theorem stieltjes_iff (hm : HasMoments μ) (r : ℝ) :
    Stieltjes (average hm - (r:ℂ) • evalZero) ↔ MomentBound hm r := by
  have hs : Stieltjes (average hm) :=
    (HalfFock.Moments.positive_iff _).mp (mixture_positive hm)
  have he (q : ℂ[X]) : Nonnegative ((average hm - (r:ℂ) • evalZero) (square q)) ↔
      r * ‖q.eval 0‖^2 ≤ (average hm (square q)).re := by
    rw [LinearMap.sub_apply,LinearMap.smul_apply,evalZero_square,smul_eq_mul,
      ← Complex.ofReal_mul,Nonnegative,Complex.sub_im,Complex.ofReal_im,sub_zero,
      Complex.sub_re,Complex.ofReal_re,sub_nonneg]
    exact and_iff_right (hs q).1.1
  constructor
  · intro H q
    exact (he q).mp (H q).1
  · intro hb q
    refine ⟨(he q).mpr (hb q),?_⟩
    have hz : evalZero (X * square q) = 0 := by
      change (X * square q).eval 0 = 0
      rw [eval_mul,eval_X,zero_mul]
    rw [LinearMap.sub_apply,LinearMap.smul_apply,hz,smul_zero,sub_zero]
    exact (hs q).2

theorem Represents.bound_iff (h : Represents J μ) (hm : HasMoments μ) (r : ℝ) :
    Dominates J r ↔ MomentBound hm r :=
  (h.stieltjes hm r).trans (stieltjes_iff hm r)

theorem Represents.moment_test [CompleteSpace E] (h : Represents J μ)
    (hm : HasMoments μ) (r : ℝ) : r ≤ weight J ↔ MomentBound hm r := by
  rw [← h.bound_iff hm]
  exact ⟨fun hr p => (mul_le_mul_of_nonneg_right hr (sq_nonneg _)).trans (weight_dominates J p),
    weight_max J⟩

theorem Represents.vector_test [CompleteSpace E] (h : Represents J μ)
    (hm : HasMoments μ) (hu : IsProbabilityMeasure μ) (hd : DenseRange J) :
    (∃ v : E, v ≠ 0 ∧ ∀ N p, ⟪v,J (Hcyc u Λ N p)⟫_ℂ = 0) ↔
      ∃ r : ℝ, 0 < r ∧ MomentBound hm r := by
  rw [solution_iff_atomic J (h.kinematic hm hu) hd,← bounded_iff J (h.kinematic hm hu),
    bounded_iff_dominates]
  simp only [h.bound_iff hm]

#print axioms Represents.stieltjes
#print axioms stieltjes_iff
#print axioms Represents.moment_test
#print axioms Represents.vector_test
end ADM.Quantum.JetStates
