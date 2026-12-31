import SliceAccuracyRoundIndependent
import SliceAccuracyRoundOverlap

/-! # Symmetric normalization of all rounded sectors on the original Hilbert space -/
noncomputable section
namespace ADM.Slice.Accuracy
open Pair Round
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1350000

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [Fintype ι] {P : ι → Op E} {δ ε : ℝ}

/-- The same formula for all outcomes. The construction uses neither a
tolerance nor a choice of ordering. -/
def repair (P : ι → Op E) (i : ι) : Op E :=
  Round.normalize (aggregate P) * snap (P i) * Round.normalize (aggregate P)

theorem repair_self (P : ι → Op E) (i : ι) : IsSelfAdjoint (repair P i) := by
  rw [IsSelfAdjoint,repair,star_mul,star_mul,(normalize_self _).star_eq,
    (snap_projection _).isSelfAdjoint.star_eq,mul_assoc]

theorem repair_total (h : ‖aggregate P - 1‖ ≤ 1/2) : ∑ i, repair P i = 1 := by
  unfold repair
  rw [← Finset.sum_mul,← Finset.mul_sum]
  exact normalize_sandwich (aggregate_self P) h

theorem repair_products [DecidableEq ι] (ha : ∀ i, IsSelfAdjoint (P i))
    (hd : 0 ≤ δ) (hx : ∀ i j, i ≠ j → ‖P i * P j‖ ≤ δ)
    (h : ‖aggregate P - 1‖ ≤ 1/2) (hs : (Fintype.card ι : ℝ) * (4*δ) < 1) (i j : ι) :
    repair P i * repair P j = if i = j then repair P i else 0 := by
  have hg (k l : ι) (hne : k ≠ l) : ‖snap (P k) * snap (P l)‖ ≤ 4 * δ :=
    (snap_overlap (ha k) (ha l)).trans
      (mul_le_mul_of_nonneg_left (hx k l hne) (by norm_num))
  exact sandwich_products (F := fun k => snap (P k)) (by positivity) hs hg
    (fun k => (snap_projection _).isIdempotentElem)
    (normalize_inverse (aggregate_self P) h) i j

theorem repair_close (ha : ∀ i, IsSelfAdjoint (P i)) (ht : ∑ i, P i = 1)
    (hd : 0 ≤ δ) (hx : ∀ i j, i ≠ j → ‖P i * P j‖ ≤ δ)
    (h : ‖aggregate P - 1‖ ≤ 1/2) (i : ι) :
    ‖repair P i - P i‖ ≤ 14 * (Fintype.card ι : ℝ) * δ := by
  let W := Round.normalize (aggregate P)
  let R := snap (P i)
  have hW : ‖W‖ ≤ 2 := normalize_norm (aggregate_self P) h
  have hl : ‖(W-1)*R‖ ≤ (Fintype.card ι : ℝ) * (4*δ) :=
    (normalize_partial (aggregate_self P) h R).trans (sector_error ha hd hx i)
  have hr : ‖R*(W-1)‖ ≤ (Fintype.card ι : ℝ) * (4*δ) := by
    have hs : IsSelfAdjoint (W-1) := (normalize_self _).sub (IsSelfAdjoint.one _)
    have he : IsSelfAdjoint R := (snap_projection _).isSelfAdjoint
    rwa [← norm_star ((W-1)*R),star_mul,he.star_eq,hs.star_eq] at hl
  have ht' : ‖(W-1)*R*W‖ ≤ ((Fintype.card ι : ℝ) * (4*δ)) * 2 :=
    (norm_mul_le _ _).trans (mul_le_mul hl hW (norm_nonneg _) (by positivity))
  have he : repair P i - R = (W-1)*R*W + R*(W-1) := by
    change W * R * W - R = _
    rw [sub_mul,one_mul,sub_mul,mul_sub,mul_one]
    abel
  have he' : ‖repair P i - R‖ ≤ ((Fintype.card ι : ℝ) * (4*δ)) * 2 +
      (Fintype.card ι : ℝ) * (4*δ) := by
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add ht' hr)
  refine (norm_sub_le_norm_sub_add_norm_sub (repair P i) R (P i)).trans ?_
  exact (add_le_add he' (snap_error ha ht hd hx i)).trans_eq (by ring)

/-- Explicit uniform bound, valid even without assuming that the given
self-adjoint partition of unity is positive. -/
theorem repair_spec [DecidableEq ι] (ha : ∀ i, IsSelfAdjoint (P i)) (ht : ∑ i, P i = 1)
    (hd : 0 ≤ δ) (hx : ∀ i j, i ≠ j → ‖P i * P j‖ ≤ δ)
    (hs : 4 * (Fintype.card ι : ℝ)^2 * δ < 1) :
    (∀ i, IsSelfAdjoint (repair P i)) ∧ (∑ i, repair P i = 1) ∧
    (∀ i j, repair P i * repair P j = if i = j then repair P i else 0) ∧
    ∀ i, ‖repair P i - P i‖ ≤ 14 * (Fintype.card ι : ℝ) * δ := by
  have ht' : ‖aggregate P - 1‖ ≤ 1/2 :=
    (aggregate_error ha ht hd hx).trans (by linarith only [hs])
  have hc : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ)^2 := by
    exact_mod_cast (show Fintype.card ι ≤ Fintype.card ι ^ 2 by
      suffices ∀ n : ℕ, n ≤ n ^ 2 from this _
      intro n
      rcases n with _|n
      · simp
      · nlinarith)
  have hh : (Fintype.card ι : ℝ) * (4*δ) < 1 := by
    linarith only [hs,mul_le_mul_of_nonneg_right hc hd]
  exact ⟨repair_self P,repair_total ht',repair_products ha hd hx ht' hh,repair_close ha ht hd hx ht'⟩

#print axioms repair_self
#print axioms repair_total
#print axioms repair_products
#print axioms repair_close
#print axioms repair_spec
end ADM.Slice.Accuracy
