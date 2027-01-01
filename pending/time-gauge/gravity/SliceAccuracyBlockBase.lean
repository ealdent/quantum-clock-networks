import SliceAccuracyBase
import SliceAccuracyVarianceBase

/-! # Grouping repeated measurement labels and controlling their overlaps -/
noncomputable section
namespace ADM.Slice.Accuracy
open Pair
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1500000

variable {ι σ : Type} [Fintype ι] [DecidableEq σ] {ε δ : ℝ}

/-- Sum the effects with the same geometric label. -/
def grouped {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : ι → σ) (P : ι → Op E) (u : σ) : Op E :=
  ∑ i with s i = u, P i

theorem grouped_sum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype σ]
    (s : ι → σ) (P : ι → Op E) : ∑ u, grouped s P u = ∑ i, P i :=
  Finset.sum_fiberwise Finset.univ s P

theorem grouped_total [Fintype σ] (D : Device ι) (s : ι → σ) :
    ∑ u, grouped s D.effect u = 1 := (grouped_sum s D.effect).trans D.total

theorem grouped_self (D : Device ι) (s : ι → σ) (u : σ) :
    IsSelfAdjoint (grouped s D.effect u) := by
  rw [IsSelfAdjoint, grouped, star_sum]
  exact Finset.sum_congr rfl fun i _ => D.self i

/-- Original and grouped effects are compared by quadratic forms. -/
theorem grouped_bounds (D : Device ι) (s : ι → σ) (u : σ) (x : D.H) :
    0 ≤ (⟪x,grouped s D.effect u x⟫_ℂ).re ∧
      (⟪x,grouped s D.effect u x⟫_ℂ).re ≤ ‖x‖^2 := by
  let d : Resolve.Detector ι D.H := ⟨fun _ => 0,D.effect,D.total,D.pos,D.self⟩
  exact d.event_bounds (Finset.univ.filter (fun i => s i = u)) x

theorem grouped_dominates (D : Device ι) (s : ι → σ) (i : ι) (x : D.H) :
    ‖D.effect i x‖^2 ≤ (⟪x,grouped s D.effect (s i) x⟫_ℂ).re := by
  classical
  let d : Resolve.Detector ι D.H := ⟨fun _ => 0,D.effect,D.total,D.pos,D.self⟩
  have hi : ({i} : Finset ι) ⊆ Finset.univ.filter (fun j => s j = s i) := by simp
  have h := (d.event_sq_le {i} x).trans (d.event_mono hi x)
  rw [Resolve.Detector.event, Finset.sum_singleton] at h
  exact h

private theorem norm_subset {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (X : ι → Op E) (S : Finset ι) (hd : 0 ≤ δ) (hx : ∀ i ∈ S, ‖X i‖ ≤ δ) :
    ‖∑ i ∈ S, X i‖ ≤ (Fintype.card ι : ℝ) * δ := by
  refine (norm_sum_le S _).trans ((Finset.sum_le_sum hx).trans ?_)
  calc
    _ ≤ ∑ _ : ι, δ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun _ _ _ => hd)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Only pairs from different groups enter the estimate. -/
theorem grouped_overlap (D : Device ι) (s : ι → σ) (hd : 0 ≤ δ)
    (hx : ∀ i j, s i ≠ s j → ‖D.effect i * D.effect j‖ ≤ δ)
    (u v : σ) (huv : u ≠ v) :
    ‖grouped s D.effect u * grouped s D.effect v‖ ≤ (Fintype.card ι : ℝ)^2 * δ := by
  rw [grouped, grouped, Finset.sum_mul, sq, mul_assoc]
  apply norm_subset _ _ (mul_nonneg (Nat.cast_nonneg _) hd)
  intro i hi
  rw [Finset.mul_sum]
  apply norm_subset _ _ hd
  intro j hj
  apply hx
  rwa [(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2]

/-- Direct linear leakage estimate for every original label. -/
theorem grouped_leak (D : Device ι) (s : ι → σ) (hd : 0 ≤ δ)
    (hx : ∀ i j, s i ≠ s j → ‖D.effect i * D.effect j‖ ≤ δ) (i : ι) :
    ‖D.effect i * (1 - grouped s D.effect (s i))‖ ≤ (Fintype.card ι : ℝ) * δ := by
  have he : 1 - grouped s D.effect (s i) = ∑ j with ¬s j = s i, D.effect j := by
    rw [← D.total, grouped, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j => s j = s i) D.effect, add_sub_cancel_left]
  rw [he, Finset.mul_sum]
  exact norm_subset _ _ hd fun j hj => hx i j (Ne.symm (Finset.mem_filter.mp hj).2)

#print axioms grouped_total
#print axioms grouped_self
#print axioms grouped_dominates
#print axioms grouped_overlap
#print axioms grouped_leak
end ADM.Slice.Accuracy
