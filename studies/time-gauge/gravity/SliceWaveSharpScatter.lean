import SliceWaveSharpSlot

/-! # Orthogonal momentum channels for the bounded form lift -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

namespace Bounded
open Particles (Occ H E j space time evolution rot project fixed ground vacuum)
open scoped InnerProduct
open ContinuousLinearMap

variable {a b : Momentum → ℂ}

def ray (a : Momentum → ℂ) (k : Momentum) (v : E) : H :=
  if k = 0 then 0 else a k • site k v

def packet (a : Momentum → ℂ) (s : Finset Momentum) (v : E) : H :=
  ∑ k ∈ s, ray a k v

theorem ray_inner (a b : Momentum → ℂ) (k l : Momentum) (v w : E) :
    ⟪ray a k v,ray b l w⟫_ℂ =
      if k = l then (if k = 0 then 0 else link a b k) * ⟪v,w⟫_ℂ else 0 := by
  by_cases h : k = l
  · subst l
    rw [if_pos rfl,ray,ray]
    split
    · rw [inner_zero_left,zero_mul]
    rw [inner_smul_left,inner_smul_right,LinearIsometry.inner_map_map,link,mul_assoc]
  rw [if_neg h,ray,ray]
  split_ifs
  · exact inner_zero_left _
  · exact inner_zero_left _
  · exact inner_zero_right _
  rw [inner_smul_left,inner_smul_right,orthogonal h,mul_zero,mul_zero]

theorem packet_inner (a b : Momentum → ℂ) (s : Finset Momentum) (v w : E) :
    ⟪packet a s v,packet b s w⟫_ℂ =
      (∑ k ∈ s, if k = 0 then 0 else link a b k) * ⟪v,w⟫_ℂ := by
  rw [packet,packet,sum_inner,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [inner_sum,ray_inner]
  rw [Finset.sum_ite_eq_of_mem s k (fun _ =>
    (if k = 0 then 0 else link a b k) * ⟪v,w⟫_ℂ) hk]

theorem packet_norm (a : Momentum → ℂ) (s : Finset Momentum) (v : E) :
    ‖packet a s v‖^2 ≤ ∑ k ∈ s, ‖a k‖^2 * ‖v‖^2 := by
  have he : ‖packet a s v‖^2 =
      (∑ k ∈ s, if k = 0 then 0 else ‖a k‖^2) * ‖v‖^2 := by
    apply Complex.ofReal_injective
    push_cast
    have h := packet_inner a a s v v
    simp only [link,Complex.conj_mul',inner_self_eq_norm_sq_to_K] at h
    simpa only [apply_ite Complex.ofReal,Complex.ofReal_zero,Complex.ofReal_pow] using h
  rw [he,Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  split
  · exact sq_nonneg _
  · exact le_rfl

theorem ray_sum (ha : Summable (fun k => ‖a k‖^2)) (v : E) :
    Summable (fun k => ray a k v) := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp (ha.mul_right (‖v‖^2)) (ε^2) (by positivity)
  refine ⟨s,fun t ht => ?_⟩
  have h := hs t ht
  rw [Real.norm_eq_abs] at h
  exact lt_of_not_ge fun he => (not_lt_of_ge ((pow_le_pow_left₀ hε.le he 2).trans
    ((packet_norm a t v).trans (le_abs_self _)))) h

theorem packet_limit (ha : Summable (fun k => ‖a k‖^2)) (v : E) :
    Tendsto (fun s => packet a s v) atTop (𝓝 (∑' k, ray a k v)) := (ray_sum ha v).hasSum

def scatterLinear (a : Momentum → ℂ) (ha : Summable fun k => ‖a k‖^2) : E →ₗ[ℂ] H where
  toFun v := ∑' k, ray a k v
  map_add' v w := by
    rw [← (ray_sum ha v).tsum_add (ray_sum ha w)]
    exact tsum_congr fun k => by simp only [ray]; split <;> simp [smul_add]
  map_smul' c v := by
    rw [← (ray_sum ha v).tsum_const_smul]
    exact tsum_congr fun k => by simp only [ray]; split <;> simp [smul_comm (a k)]

theorem scatter_bound (ha : Summable (fun k => ‖a k‖^2)) (v : E) :
    ‖scatterLinear a ha v‖ ≤ Real.sqrt (∑' k, ‖a k‖^2) * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))]
  refine le_of_tendsto_of_tendsto' ((packet_limit ha v).norm.pow 2)
    (ha.hasSum.mul_const (‖v‖^2)) fun s => ?_
  simpa only [Finset.sum_mul] using packet_norm a s v

def scatter (a : Momentum → ℂ) (ha : Summable fun k => ‖a k‖^2) : E →L[ℂ] H :=
  (scatterLinear a ha).mkContinuous _ (scatter_bound ha)

theorem scatter_limit (ha : Summable (fun k => ‖a k‖^2)) (v : E) :
    Tendsto (fun s => packet a s v) atTop (𝓝 (scatter a ha v)) := packet_limit ha v

theorem scatter_sum (ha : Summable (fun k => ‖a k‖^2)) (v : E) :
    HasSum (fun k => ray a k v) (scatter a ha v) := (ray_sum ha v).hasSum

#print axioms packet_inner
#print axioms scatter_bound
#print axioms scatter_sum
end Bounded
end ADM.Slice.WaveSharp
