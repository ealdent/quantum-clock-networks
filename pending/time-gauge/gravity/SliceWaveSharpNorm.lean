import SliceWaveSharpCCR

/-! # Uniform finite-sum field estimates on a number sector -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick (Fock basis basis_left)
namespace Particles

variable {N : ℕ} {x : D}

theorem death_sq (hx : Below N (j x)) (s : Finset Momentum) (a : Momentum → ℂ) :
    ‖j (death s a x)‖^2 ≤ (∑ k ∈ s, ‖a k‖^2) * ((N:ℝ) * ‖j x‖^2) := by
  simp only [death,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_smul,RCLike.norm_conj]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ (fun k => ‖a k‖) (fun k => ‖j (lower k x)‖)).trans
    (mul_le_mul_of_nonneg_left (lower_bound hx s) (by positivity))

theorem birth_sq (s : Finset Momentum) (a : Momentum → ℂ) (x : D) :
    ‖j (birth s a x)‖^2 = ‖j (death s a x)‖^2 + (∑ k ∈ s, ‖a k‖^2) * ‖j x‖^2 := by
  have hz := adj s a x (birth s a x)
  rw [← Module.End.mul_apply,canonical,LinearMap.add_apply,LinearMap.smul_apply,
    Module.End.one_apply,map_add,map_smul,inner_add_right,inner_smul_right,Module.End.mul_apply,
    ← adj' s a x (death s a x),inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hz
  simp only [link,Complex.conj_mul'] at hz
  apply Complex.ofReal_injective
  push_cast
  exact hz

def term (a : Momentum → ℂ) (k : Momentum) (x : D) : H :=
  a k • j (raise k x) + conj (a k) • j (lower k x)

theorem trunc_apply (s : Finset Momentum) (a : Momentum → ℂ) (x : D) :
    j (trunc s a x) = ∑ k ∈ s, term a k x := by
  simp only [trunc,birth,death,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    map_add,map_smul,map_sum,term,Finset.sum_add_distrib]

def toll (N : ℕ) (x : D) : ℝ := (4*(N:ℝ)+2) * ‖j x‖^2

theorem trunc_bound (hx : Below N (j x)) (s : Finset Momentum) (a : Momentum → ℂ) :
    ‖j (trunc s a x)‖^2 ≤ (∑ k ∈ s, ‖a k‖^2) * toll N x := by
  rw [trunc,LinearMap.add_apply,map_add]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  have hb := birth_sq s a x
  have hd := death_sq hx s a
  unfold toll
  nlinarith only [hb,hd,sq_nonneg (‖j (birth s a x)‖-‖j (death s a x)‖)]

theorem term_sum {a : Momentum → ℂ} (ha : Summable (fun k => ‖a k‖^2)) (x : D) :
    Summable fun k => term a k x := by
  obtain ⟨N,hx⟩ := below x
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp (ha.mul_right (toll N x)) (ε^2) (by positivity)
  refine ⟨s,fun t ht => ?_⟩
  have h := hs t ht
  rw [← Finset.sum_mul,Real.norm_eq_abs] at h
  rw [← trunc_apply]
  exact lt_of_not_ge fun he => (not_lt_of_ge ((pow_le_pow_left₀ hε.le he 2).trans
    ((trunc_bound hx t a).trans (le_abs_self _)))) h

#print axioms death_sq
#print axioms birth_sq
#print axioms term_sum
end Particles
end ADM.Slice.WaveSharp
