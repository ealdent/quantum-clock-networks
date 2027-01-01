import TorusCanonicalEffectsBlock

/-! # Complete positivity of mixing with a disjoint clock pointer -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Apparatus
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick.Infinite (AllOcc neutral End momentum)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
open Fock.Convention (convert)
open Pair.Sample (Positive ev IsPOVM)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000
variable {ι : Type*} [Fintype ι] {A : ι → ι → End} {K : End}

theorem observe_block (U : Physical) (ha : BlockPos A) :
    BlockPos (fun i j => observe U (A i j)) := by
  intro x
  have he (i j : ι) : ⟪x i,observe U (A i j) (x j)⟫_ℂ =
      ⟪U (x i),A i j (U (x j))⟫_ℂ := by
    rw [observe_apply,← U.inner_map_map (x i),LinearIsometryEquiv.apply_symm_apply]
  simp only [he]
  exact ha (fun i => U (x i))

private theorem complement_norm (hs : IsSelfAdjoint K) (hk : ‖K‖ ≤ 1)
    (n : ℕ) (k : Fin (n+1)) : ‖1 - Bernstein.W K n k‖ ≤ 1 := by
  let f (j : Fin (n+1)) : End := 1 - if j = k then 1 else 0
  have hh : Bernstein.blend K n f = 1 - Bernstein.W K n k := by
    simp only [Bernstein.blend,f,mul_sub,mul_one,mul_ite,mul_zero,Finset.sum_sub_distrib,
      Bernstein.W_sum,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [← hh]
  refine Bernstein.blend_norm hs hk (fun j => ?_) (fun j => ?_)
  · by_cases h : j = k
    · rw [show f j = 0 by simp [f,h]]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        (fun x => by rw [ContinuousLinearMap.zero_apply,norm_zero,one_mul]; exact norm_nonneg _)
    · rw [show f j = 1 by simp [f,h]]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        (fun x => by rw [ContinuousLinearMap.one_apply,one_mul])
  · by_cases h : j = k
    · rw [show f j = 0 by simp [f,h]]
      exact Commute.zero_left _
    · rw [show f j = 1 by simp [f,h]]
      exact Commute.one_left _

theorem bernstein_block (ha : BlockPos A) (hs : IsSelfAdjoint K) (hk : ‖K‖ ≤ 1)
    (hc : ∀ i j, Commute (A i j) K) (n : ℕ) (k : Fin (n+1)) :
    BlockPos (fun i j => Bernstein.W K n k * A i j) := by
  have hsub {R : Type} [Ring R] [StarRing R] {Z : R} (hz : IsSelfAdjoint Z) :
      IsSelfAdjoint (1 - Z) := by
    rw [isSelfAdjoint_iff,star_sub,star_one,hz.star_eq]
  have hb := block_weight ha (hsub (R:=End) (Bernstein.W_sa hs n k))
    (fun i j => (Commute.one_left _).sub_left (Bernstein.W_commute (hc i j) n k).symm)
    (complement_norm hs hk n k)
  simpa only [sub_sub_cancel] using hb

theorem block_sum {κ : Type*} [Fintype κ] {B : κ → ι → ι → End}
    (hb : ∀ k, BlockPos (B k)) :
    BlockPos (fun i j => ∑ k, B k i j) := by
  intro x
  have hp := Finset.sum_nonneg (s:=Finset.univ) (fun k _ => hb k x)
  simp only [ContinuousLinearMap.sum_apply,inner_sum,Complex.re_sum]
  rw [Finset.sum_comm] at hp
  refine hp.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.sum_comm]

#print axioms observe_block
#print axioms bernstein_block
#print axioms block_sum
end ADM.Quantum.Osgood.Quadratic.Canonical.Apparatus
