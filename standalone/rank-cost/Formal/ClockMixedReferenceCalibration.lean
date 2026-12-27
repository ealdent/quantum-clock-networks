import Formal.ClockMixedReferenceCount

/-!
Uniform additive error on trace-one input matrices is equivalent
to the homogeneous vector inequalities used by the rank proof.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.MixedReference
open Readout Resonance Register Offset Apparatus Grouped

open Selection Witness BinaryStates
open scoped ComplexOrder MatrixOrder Kronecker
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {H P : Operator X} {K : Operator Y} {E : I → ℝ}

variable {ε : ℝ} (D : Device H Y) (A : Challenge.Reader H I)

def Accurate (D : Device H Y) (P : Operator X) (ε : ℝ) :=
  ∀ ρ, State ρ → |D.yes ρ - probability P ρ| ≤ ε

theorem to_vectors (t : Accurate D P ε)
    (e : ∀ ρ : Mat X, ρ.PosSemidef → D.yes ρ = probability (induced A) ρ) :
    Storage.accurate P A.r A.T ε := by
  intro x
  change |A.yes x - mean P x| ≤ ε * weight x
  rcases (weight_nn x).eq_or_lt with h|h
  · have z := (weight_zero x).mp h.symm
    have u := A.range x
    have g : mean P x = 0 := by rw [z,mean]; simp [dot]
    rw [g,sub_zero,abs_of_nonneg u.1,← h,mul_zero]
    exact u.2.trans h.symm.le
  have y := Challenge.unit_weight x h
  have u := t (ray (Challenge.unit x)) ⟨ray_psd _, by rw [trace_ray,y,Complex.ofReal_one]⟩
  rw [ray_equiv D e,prob_ray] at u
  have a : weight x * mean P (Challenge.unit x) = mean P x := by
    rw [Challenge.unit,scaled_mean,Challenge.amplitude_sq,← mul_assoc,mul_inv_cancel₀ h.ne',one_mul]
  have k := mul_le_mul_of_nonneg_left u h.le
  rw [← abs_of_pos h,← abs_mul] at k
  simpa only [abs_of_pos h,mul_sub,Challenge.evaluate,a,mul_comm (weight x) ε] using k

theorem from_vectors (t : Storage.accurate P A.r A.T ε)
    (e : ∀ ρ : Mat X, ρ.PosSemidef → D.yes ρ = probability (induced A) ρ) :
    Accurate D P ε := by
  intro ρ b
  rw [e _ b.positive]
  have g := b.normalized
  obtain ⟨x,rfl⟩ := ProgramPacking.rays b.positive
  have n : ∑ i, weight (x i) = 1 := by
    apply Complex.ofReal_injective
    simpa only [Matrix.trace_sum,trace_ray,Complex.ofReal_sum,Complex.ofReal_one] using g
  rw [sum_prob,sum_prob,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, ε * weight (x i) := by
      apply sum_le_sum
      intro i _
      rw [prob_ray,prob_ray,BinaryStates.recover]
      exact t _
    _ = ε := by rw [← mul_sum,n,mul_one]

end ClockNetwork.MixedReference
