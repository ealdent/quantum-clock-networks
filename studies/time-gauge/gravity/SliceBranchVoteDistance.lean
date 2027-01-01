import SliceBranchVote

/-! # A uniform distance from every orthogonal projection, even noncommuting ones -/
noncomputable section
namespace ADM.Slice.Branch.Vote
open Quantum Quantum.Osgood.Pair Quantum.AntiWick.Infinite
open Finset
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1350000

variable {K : AntiWick.Infinite.End} {n : ℕ}

open scoped ContinuousFunctionalCalculus
namespace Functional

private theorem spectral_distance {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
    [CompleteSpace A] [NormedAlgebra ℝ A] {F P : A} {r : ℝ}
    (hp : IsStarProjection P) (hr : r ∈ spectrum ℝ F) :
    1/2 ≤ |r - 1/2| + ‖F - P‖ := by
  obtain (hs|hn) := subsingleton_or_nontrivial A
  · rw [spectrum.of_subsingleton] at hr
    exact (Set.notMem_empty _ hr).elim
  let Z := 1-P-P
  have hZ : Z * Z = 1 := by
    have hi : P*P = P := hp.isIdempotentElem
    simp only [Z,sub_mul,mul_sub,one_mul,mul_one,hi]
    abel
  have hs : IsSelfAdjoint Z := ((IsSelfAdjoint.one A).sub hp.isSelfAdjoint).sub hp.isSelfAdjoint
  have hnorm : ‖Z‖ = 1 := by
    have h := hs.norm_mul_self
    rw [hZ,CStarRing.norm_one] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [one_pow,← h])
  let e : Aˣ := ⟨(1/2:ℝ) • Z,(2:ℝ) • Z,
    by rw [smul_mul_assoc,mul_smul_comm,smul_smul,hZ]; norm_num,
    by rw [smul_mul_assoc,mul_smul_comm,smul_smul,hZ]; norm_num⟩
  have he : (e : A) = (1/2:ℝ) • (1:A) - P := by
    change (1/2:ℝ) • (1-P-P) = _
    rw [sub_sub,← two_smul ℝ P,smul_sub,smul_smul]
    norm_num
  have hn : ‖(↑e⁻¹ : A)‖⁻¹ = 1/2 := by
    change ‖(2:ℝ) • Z‖⁻¹ = _
    rw [norm_smul,hnorm]
    norm_num
  by_contra! hlt
  have hd : ‖(algebraMap ℝ A r - F) - ↑e‖ < ‖(↑e⁻¹ : A)‖⁻¹ := by
    rw [hn,he,Algebra.algebraMap_eq_smul_one,sub_sub_sub_comm,← sub_smul]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_smul,CStarRing.norm_one,Real.norm_eq_abs,mul_one]
    exact hlt
  exact (spectrum.mem_iff.mp hr) (e.ofNearby _ hd).isUnit

theorem distance {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
    [CompleteSpace A] [NormedAlgebra ℝ A]
    [IsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint] {K P : A}
    (hk : IsSelfAdjoint K) (h0 : (0:ℝ) ∈ spectrum ℝ K)
    (hp : IsStarProjection P) (n : ℕ) :
    1/2 ≤ |probability n 0 - 1/2| + ‖binomial K n - P‖ := by
  refine spectral_distance hp ?_
  rw [effect_eq hk,cfc_map_spectrum (probability n) K hk (probability_continuous n).continuousOn]
  exact ⟨0,h0,rfl⟩
end Functional

local instance : CStarAlgebra AntiWick.Infinite.End where

variable {P : AntiWick.Infinite.End}

theorem distance_at_zero (hk : IsSelfAdjoint K) (h0 : (0:ℝ) ∈ spectrum ℝ K)
    (hp : IsStarProjection P) (n : ℕ) :
    1/2 ≤ |probability n 0 - 1/2| + ‖effect K n - P‖ := by
  simpa only [effect,Sample.event,Sample.measurement,Sample.effect,Sample.yes,Sample.no,
    Functional.binomial,Functional.yes,Functional.no,Complex.coe_smul] using
    Functional.distance hk h0 hp n

theorem distance (hk : IsSelfAdjoint K)
    (hz : ∀ ε : ℝ, 0 < ε → ∃ x : Sample.Hilbert, ‖x‖ = 1 ∧ ‖K x‖ < ε)
    (hp : IsStarProjection P) (hn : 0 < n) : 1/4 ≤ ‖effect K n - P‖ := by
  have h := distance_at_zero hk (zero_mem hz) hp n
  rw [abs_of_nonneg (sub_nonneg.mpr (at_zero hn).1)] at h
  linarith only [h,(at_zero hn).2]

theorem distance_odd (hk : IsSelfAdjoint K)
    (hz : ∀ ε : ℝ, 0 < ε → ∃ x : Sample.Hilbert, ‖x‖ = 1 ∧ ‖K x‖ < ε)
    (hp : IsStarProjection P) (hn : Odd n) : 1/2 ≤ ‖effect K n - P‖ := by
  have h := distance_at_zero hk (zero_mem hz) hp n
  rwa [at_zero_odd hn,sub_self,abs_zero,zero_add] at h

#print axioms distance
#print axioms distance_odd
end ADM.Slice.Branch.Vote
