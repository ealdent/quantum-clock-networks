import SlicePairBase
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Finite measurements with real decoded readings -/
noncomputable section
namespace ADM.Slice.Resolve
open Pair
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

/-- A finite POVM with a fixed real reading for every outcome. -/
structure Detector (ι E : Type) [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  value : ι → ℝ
  effect : ι → Pair.Op E
  total : ∑ i, effect i = 1
  positive : ∀ i x, 0 ≤ (⟪x,effect i x⟫_ℂ).re
  self : ∀ i, IsSelfAdjoint (effect i)

namespace Detector
variable {ι E : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (D : Detector ι E)

def good (d t : ℝ) : Finset ι := Finset.univ.filter fun i => |D.value i-t| ≤ d

def success (d t : ℝ) (x : E) : ℝ :=
  (⟪x,(∑ i ∈ D.good d t, D.effect i) x⟫_ℂ).re

@[simp] theorem mem_good {i : ι} {d t : ℝ} :
    i ∈ D.good d t ↔ |D.value i-t| ≤ d := by simp [good]

theorem good_disjoint {d s t : ℝ} (hst : 2*d < |t-s|) :
    Disjoint (D.good d s) (D.good d t) := by
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  have hk := abs_sub_le t (D.value i) s
  rw [abs_sub_comm t (D.value i)] at hk
  linarith only [D.mem_good.mp hi,D.mem_good.mp hj,hk,hst]

/-- Sum of effects for an arbitrary event. -/
def event (S : Finset ι) : Op E := ∑ i ∈ S, D.effect i

theorem event_self (S : Finset ι) : IsSelfAdjoint (D.event S) := by
  rw [IsSelfAdjoint,event,star_sum]
  exact Finset.sum_congr rfl fun i _ => D.self i

theorem event_sum (S : Finset ι) (x : E) :
    (⟪x,D.event S x⟫_ℂ).re = ∑ i ∈ S, (⟪x,D.effect i x⟫_ℂ).re := by
  rw [event,ContinuousLinearMap.sum_apply,inner_sum,Complex.re_sum]

theorem event_mono {S T : Finset ι} (h : S ⊆ T) (x : E) :
    (⟪x,D.event S x⟫_ℂ).re ≤ (⟪x,D.event T x⟫_ℂ).re := by
  rw [event_sum,event_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => D.positive i x

theorem event_bounds (S : Finset ι) (x : E) :
    0 ≤ (⟪x,D.event S x⟫_ℂ).re ∧ (⟪x,D.event S x⟫_ℂ).re ≤ ‖x‖^2 := by
  constructor
  · rw [event_sum]
    exact Finset.sum_nonneg fun i _ => D.positive i x
  refine (D.event_mono (Finset.subset_univ S) x).trans_eq ?_
  rw [event,D.total,ContinuousLinearMap.one_apply]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) x

#print axioms good_disjoint
#print axioms event_self
#print axioms event_bounds
end Detector
end ADM.Slice.Resolve
