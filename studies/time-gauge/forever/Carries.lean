import Comoving
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.Module.Star
import Mathlib.Analysis.InnerProductSpace.Adjoint

/- If two quantities move with Schrödinger's equation, so do their sums, products and
   adjoints. -/
namespace Carries
open Filter Topology Complex Bracket Comoving

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {A A' K : ℝ → F →L[ℂ] F} {ω : ℝ → ℝ} {s₀ : ℝ}

theorem smul (c : ℂ) (h : Along A K ω s₀) : Along (fun s => c • A s) K ω s₀ where
  rate s hs := by
    refine ((h.rate s hs).const_smul c).congr_deriv ?_
    unfold br; rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_comm]

theorem mul (h : Along A K ω s₀) (h' : Along A' K ω s₀) : Along (fun s => A s * A' s) K ω s₀ where
  rate s hs := by
    refine ((h.rate s hs).fun_mul (h'.rate s hs)).congr_deriv ?_
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add]
    congr 1; unfold br; noncomm_ring

theorem sum {A : ℕ → ℝ → F →L[ℂ] F} (h : ∀ j, Along (A j) K ω s₀) (m : ℕ) : Along (fun s => ∑ j ∈ Finset.range m, A j s) K ω s₀ where
  rate s hs := by
    refine (HasDerivWithinAt.fun_sum fun j _ => (h j).rate s hs).congr_deriv ?_
    rw [← Finset.smul_sum]
    congr 1; unfold br; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]

theorem star [CompleteSpace F] (h : Along A K ω s₀) (sa : ∀ s, s₀ ≤ s → star (K s) = K s) : Along (fun s => star (A s)) K ω s₀ where
  rate s hs := by
    refine (((starL' ℝ : (F →L[ℂ] F) ≃L[ℝ] (F →L[ℂ] F)).toContinuousLinearMap.hasFDerivAt).comp_hasDerivWithinAt s (h.rate s hs)).congr_deriv ?_
    change Star.star ((I * ω s / 2) • br (A s) (K s)) = _
    have c : Star.star (I * (ω s : ℂ) / 2) = -(I * ω s / 2) := by
      change starRingEnd ℂ _ = _
      rw [map_div₀, map_mul, conj_I, conj_ofReal, map_ofNat]; ring
    rw [star_smul, c, br, star_sub, star_mul, star_mul, sa s hs, neg_smul, ← smul_neg]
    congr 1; unfold br; abel

#print axioms mul
#print axioms sum
#print axioms star
end Carries
