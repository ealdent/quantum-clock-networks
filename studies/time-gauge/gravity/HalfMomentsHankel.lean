import HalfMomentsStieltjes

/-!
# The two finite Hankel tests on the normalized even moments

The checks below use only finite sums. No measure-existence theorem
is needed for the exact admissibility criterion.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Moments
open Polynomial Variance
open scoped ComplexConjugate
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 245000
set_option maxHeartbeats 1200000

def Hankel (a : ℕ → ℂ) (d : ℕ) : Prop :=
  ∀ (s : Finset ℕ) (c : ℕ → ℂ),
    Nonnegative (∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * a (i+j+d))

theorem hankel_form (a : ℕ → ℂ) (d : ℕ) (s : Finset ℕ) (c : ℕ → ℂ) :
    sequence a (X^d * square (∑ i ∈ s, C (c i) * X^i)) =
      ∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * a (i+j+d) := by
  rw [square,← coe_mapRingHom,map_sum,Finset.sum_mul]
  simp only [coe_mapRingHom,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,
    Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he : (X : ℂ[X])^d * (C (conj (c i))*X^i * (C (c j)*X^j)) =
      C (conj (c i)*c j)*X^(i+j+d) := by
    rw [C_mul,pow_add,pow_add]
    ring
  rw [he,C_mul',map_smul,sequence_power,smul_eq_mul]

theorem hankel_iff (a : ℕ → ℂ) (d : ℕ) :
    Hankel a d ↔ ∀ q : ℂ[X], Nonnegative (sequence a (X^d * square q)) := by
  constructor
  · intro h q
    have he := h q.support q.coeff
    rw [← hankel_form] at he
    have hq : ∑ i ∈ q.support, C (q.coeff i)*X^i = q := sum_C_mul_X_pow_eq q
    rwa [hq] at he
  intro h s c
  rw [← hankel_form]
  exact h _

theorem stieltjes_sequence (a : ℕ → ℂ) :
    Stieltjes (sequence a) ↔ Hankel a 0 ∧ Hankel a 1 := by
  rw [hankel_iff,hankel_iff]
  simp only [pow_zero,one_mul,pow_one,Stieltjes,forall_and]

def reduced (ℓ : P →ₗ[ℂ] ℂ) (n : ℕ) := (pairings n)⁻¹ * ℓ (field 1 ^ (2*n))

theorem sequence_reduced (ℓ : P →ₗ[ℂ] ℂ) : sequence (reduced ℓ) = ℓ.comp unitLift := by
  apply monomial_ext
  intro n
  rw [sequence_power,LinearMap.comp_apply,unitLift_power,map_smul,smul_eq_mul]
  rfl

theorem reduced_sequence (a : ℕ → ℂ) : reduced ((sequence a).comp poly) = a := by
  funext n
  rw [reduced,LinearMap.comp_apply,poly_even,map_smul,sequence_power,smul_eq_mul,
    inv_mul_cancel_left₀ (pairings_ne n)]

theorem Invariant.from_reduced {ℓ : P →ₗ[ℂ] ℂ} (h : Invariant ℓ) :
    (sequence (reduced ℓ)).comp poly = ℓ := by
  rw [sequence_reduced,h.reconstruct]

theorem Invariant.hankel {ℓ : P →ₗ[ℂ] ℂ} (h : Invariant ℓ) :
    Positive ℓ ↔ Hankel (reduced ℓ) 0 ∧ Hankel (reduced ℓ) 1 := by
  rw [← stieltjes_sequence,← positive_iff,h.from_reduced]

theorem admissible (a : ℕ → ℂ) :
    Hankel a 0 ∧ Hankel a 1 ↔
      ∃! ℓ : P →ₗ[ℂ] ℂ, Invariant ℓ ∧ Positive ℓ ∧ reduced ℓ = a := by
  constructor
  · intro h
    refine ⟨(sequence a).comp poly,⟨pullback _,
      (positive_iff _).mpr ((stieltjes_sequence a).mpr h),reduced_sequence a⟩,?_⟩
    rintro ℓ ⟨hi,_,he⟩
    rw [← he,hi.from_reduced]
  rintro ⟨ℓ,⟨hi,hp,rfl⟩,_⟩
  exact hi.hankel.mp hp

theorem reduced_zero (ℓ : P →ₗ[ℂ] ℂ) : reduced ℓ 0 = ℓ 1 := by simp [reduced,pairings]

#print axioms hankel_form
#print axioms Invariant.hankel
#print axioms admissible
end ADM.Quantum.HalfFock.Moments
