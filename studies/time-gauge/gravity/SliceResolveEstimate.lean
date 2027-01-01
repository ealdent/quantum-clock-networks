import SliceResolveBase

/-! # Two localized readings in a finite POVM force small quantum overlap -/
noncomputable section
namespace ADM.Slice.Resolve
open Pair
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

namespace Detector
variable {ι E : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (D : Detector ι E)

/-- Positivity on x − Ax and the upper form bound on Ax give A² ≤ A. -/
theorem event_sq_le (S : Finset ι) (x : E) :
    ‖D.event S x‖^2 ≤ (⟪x,D.event S x⟫_ℂ).re := by
  let A := D.event S
  have hx : ⟪A x,A x⟫_ℂ = ⟪x,A (A x)⟫_ℂ := (D.event_self S).isSymmetric _ _
  have h : (⟪x-A x,A (x-A x)⟫_ℂ).re =
      (⟪x,A x⟫_ℂ).re - 2 * ‖A x‖^2 + (⟪A x,A (A x)⟫_ℂ).re := by
    simp only [map_sub,inner_sub_left,inner_sub_right,Complex.sub_re,← hx]
    rw [show (⟪A x,A x⟫_ℂ).re = ‖A x‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
    ring
  change ‖A x‖^2 ≤ (⟪x,A x⟫_ℂ).re
  have hp : 0 ≤ (⟪x-A x,A (x-A x)⟫_ℂ).re := (D.event_bounds S _).1
  have hu : (⟪A x,A (A x)⟫_ℂ).re ≤ ‖A x‖^2 := (D.event_bounds S _).2
  linarith only [h,hp,hu]

theorem event_norm (S : Finset ι) : ‖D.event S‖ ≤ 1 := by
  refine (D.event S).opNorm_le_bound zero_le_one fun x => ?_
  rw [one_mul]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)).mp
    ((D.event_sq_le S x).trans (D.event_bounds S x).2)

theorem event_miss (S : Finset ι) (x : E) :
    ‖x - D.event S x‖^2 ≤ ‖x‖^2 - (⟪x,D.event S x⟫_ℂ).re := by
  rw [norm_sub_sq (𝕜 := ℂ)]
  change ‖x‖^2 - 2 * (⟪x,D.event S x⟫_ℂ).re + ‖D.event S x‖^2 ≤ _
  linarith only [D.event_sq_le S x]

theorem exclusive {S T : Finset ι} (hst : Disjoint S T) (x : E) :
    (⟪x,D.event S x⟫_ℂ).re + (⟪x,D.event T x⟫_ℂ).re ≤ ‖x‖^2 := by
  classical
  have h := (D.event_bounds (S ∪ T) x).2
  rw [event_sum,Finset.sum_union hst] at h
  rwa [event_sum,event_sum]

/-- The two estimates can have different errors. All effects may be unsharp. -/
theorem overlap_errors {x y : E} {δ ε η s t : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hst : 2*δ < |t-s|) (hs : 1-ε ≤ D.success δ s x) (ht : 1-η ≤ D.success δ t y) :
    ‖⟪x,y⟫_ℂ‖ ≤ Real.sqrt ε + Real.sqrt η := by
  let S := D.good δ s
  let T := D.good δ t
  change 1-ε ≤ (⟪x,D.event S x⟫_ℂ).re at hs
  change 1-η ≤ (⟪y,D.event T y⟫_ℂ).re at ht
  have hxy : Disjoint S T := D.good_disjoint hst
  have hx' : ‖x-D.event S x‖ ≤ Real.sqrt ε := by
    refine Real.le_sqrt_of_sq_le ((D.event_miss S x).trans ?_)
    rw [hx,one_pow]
    linarith only [hs]
  have hy' : ‖D.event S y‖ ≤ Real.sqrt η := by
    refine Real.le_sqrt_of_sq_le ((D.event_sq_le S y).trans ?_)
    have h := D.exclusive hxy y
    rw [hy,one_pow] at h
    linarith only [h,ht]
  have hid : ⟪x,y⟫_ℂ = ⟪x - D.event S x,y⟫_ℂ + ⟪x,D.event S y⟫_ℂ := by
    have hm : ⟪D.event S x,y⟫_ℂ = ⟪x,D.event S y⟫_ℂ := (D.event_self S).isSymmetric x y
    rw [inner_sub_left,hm,sub_add_cancel]
  rw [hid]
  refine (norm_add_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans ?_)
    ((norm_inner_le_norm _ _).trans ?_))
  · rwa [hy,mul_one]
  · rwa [hx,one_mul]

theorem overlap {x y : E} {δ ε s t : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (_hd : 0 ≤ δ) (_he : 0 ≤ ε) (hst : 2*δ < |t-s|)
    (hs : 1-ε ≤ D.success δ s x) (ht : 1-ε ≤ D.success δ t y) :
    ‖⟪x,y⟫_ℂ‖ ≤ 2 * Real.sqrt ε := by
  rw [two_mul]
  exact D.overlap_errors hx hy hst hs ht

#print axioms event_norm
#print axioms event_miss
#print axioms exclusive
#print axioms overlap_errors
#print axioms overlap
end Detector
end ADM.Slice.Resolve
