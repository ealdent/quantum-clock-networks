import SliceResolveEstimate
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Finite detector capacity for separated readings and continuous windows -/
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

open Set MeasureTheory

theorem good_nonempty {δ t : ℝ} {x : E} (hs : 0 < D.success δ t x) :
    (D.good δ t).Nonempty := by
  by_contra h
  simp [success,Finset.not_nonempty_iff_eq_empty.mp h] at hs

/-- Even if each time is allowed its own probe vector, strictly positive
success at separated times forces at least that many outputs. -/
theorem outcome_count {κ : Type*} [Fintype κ] (τ : κ → ℝ) {δ : ℝ}
    (hsep : ∀ i j, i ≠ j → 2 * δ < |τ j - τ i|)
    (hs : ∀ j, ∃ x, 0 < D.success δ (τ j) x) : Fintype.card κ ≤ Fintype.card ι := by
  have h (j : κ) : ∃ i, i ∈ D.good δ (τ j) := by
    obtain ⟨x,hx⟩ := hs j
    exact D.good_nonempty hx
  choose v hv using h
  apply Fintype.card_le_of_injective v
  intro i j hij
  by_contra hn
  exact Finset.disjoint_left.mp (D.good_disjoint (hsep i j hn)) (hv i) (hij.symm ▸ hv j)

/-- The set of possible successful readings is covered by the finite
union of closed output windows, each of length 2δ. -/
theorem coverage {δ : ℝ} (hd : 0 ≤ δ) {S : Set ℝ}
    (hs : ∀ t ∈ S, ∃ x, 0 < D.success δ t x) :
    volume.real S ≤ Fintype.card ι * (2 * δ) := by
  let B : ι → Set ℝ := fun i => Icc (D.value i - δ) (D.value i + δ)
  have hc : IsCompact (⋃ i, B i) := isCompact_iUnion fun i => isCompact_Icc
  have hsub : S ⊆ ⋃ i, B i := by
    intro t ht
    obtain ⟨x,hx⟩ := hs t ht
    obtain ⟨i,hi⟩ := D.good_nonempty hx
    obtain ⟨hl,hu⟩ := abs_le.mp (D.mem_good.mp hi)
    exact mem_iUnion.mpr ⟨i,show D.value i - δ ≤ t ∧ t ≤ D.value i + δ from
      ⟨by linarith only [hu],by linarith only [hl]⟩⟩
  have hb (i : ι) : volume.real (B i) = 2 * δ := by
    rw [show B i = Icc (D.value i - δ) (D.value i + δ) from rfl,
      Real.volume_real_Icc_of_le (by linarith only [hd])]
    ring
  refine (measureReal_mono hsub hc.measure_lt_top.ne).trans
    ((measureReal_iUnion_fintype_le B).trans_eq ?_)
  simp [hb]

theorem interval_count {δ a b : ℝ} (hd : 0 ≤ δ) (hab : a ≤ b)
    (hs : ∀ t ∈ Icc a b, ∃ x, 0 < D.success δ t x) :
    b - a ≤ Fintype.card ι * (2 * δ) := by
  rw [← Real.volume_real_Icc_of_le hab]
  exact D.coverage hd hs

#print axioms outcome_count
#print axioms coverage
#print axioms interval_count
#print axioms overlap
end Detector
end ADM.Slice.Resolve
