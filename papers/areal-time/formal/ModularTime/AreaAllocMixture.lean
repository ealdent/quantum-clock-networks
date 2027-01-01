import ModularTime.AreaAllocFree

/-! Finite optimal mixtures. Weights with zero mass are omitted.
Use the saturation alternative for perfect success, or the tangent inequality otherwise. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Allocation
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Finset

variable {ι : Type*} [Fintype ι] {w X d : ι → ℝ} {a B : ℝ}

theorem mark_above_mean {z : ι → ℝ} {r : ℝ} (hw : ∀ i, 0 < w i)
    (ht : ∑ i, w i=1) (hm : r ≤ ∑ i, w i*z i) :
    ∃ i, r ≤ z i := by
  have hn : Nonempty ι := by
    by_contra! h
    simp [Finset.univ_eq_empty] at ht
  by_contra! h
  have hl := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := ι))
    (fun i _ => mul_lt_mul_of_pos_left (h i) (hw i))
  exact hm.not_gt (hl.trans_eq (by rw [← sum_mul,ht,one_mul]))

theorem mixed_sine (ha : 0 < a) (hb : B ∈ Icc (0:ℝ) (π/2))
    (hw : ∀ i, 0 < w i) (ht : ∑ i, w i=1)
    (hm : cos B ≤ ∑ i, w i*cos (X i))
    (hx : ∀ i, X i ∈ Icc (0:ℝ) (π/2))
    (hd : ∀ i, 0 ≤ d i)
    (hp : 0 < ∑ i, w i*d i)
    (hs : ∀ i, 0 < d i → 1 < a^2*(1-cos (X i)^2))
    (hz : ∀ i, d i=0 → cos (X i) < cos B ∨
      ∃ G : ℝ → ℝ, ConcaveOn ℝ (Ici 0) G ∧ (∀ z, π ≤ z → G z ≤ G π) ∧
      (∀ z ∈ Icc (0:ℝ) π, a*cos z+G z ≤ a*cos (X i)+G (X i)) ∧
      ∀ j, 0 < d j → a*cos (X i)+G (X i) ≤ a*cos (X j)+G (X j+d j)-d j) :
    1 < a*sin B := by
  obtain ⟨i,hi⟩ := mark_above_mean (z := fun i => cos (X i)) hw ht hm
  apply imply_angle ha (hx i) hb hi
  rcases (hd i).eq_or_lt with h|h
  · obtain ⟨G,hc,hl,hmax,he⟩ := (hz i h.symm).resolve_left hi.not_gt
    obtain ⟨j,hj⟩ := mark_above_mean (z := d) hw ht (le_refl _)
    have hdj := hp.trans_le hj
    exact free_sine ha (hx i) (hx j) hdj (active_sine ha (hx j) (hs j hdj))
      hc hl hmax (he j hdj)
  exact active_sine ha (hx i) (hs i h)

end ModularTime.Gowdy.HistoryReader.Allocation
