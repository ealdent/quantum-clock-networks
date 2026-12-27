import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Half-window cosine moments. Normalize the occupied energies by
π per window and fold dates about the midpoint. All the energy
differences must be zeros of a single cosine transform. -/
namespace ClockStationary
open Real Finset
noncomputable section

structure Dates (K : Type) [Fintype K] where
  w : K → ℝ
  y : K → ℝ
  pos : ∀ k, 0 < w k
  total : ∑ k, w k = 1
  lo : ∀ k, 0 ≤ y k
  hi : ∀ k, y k ≤ π/2

namespace Dates
variable {K : Type} [Fintype K] (A : Dates K)

def zero (u : ℝ) : Prop := ∑ k, A.w k * cos (u * A.y k) = 0

theorem average (b : ℝ) : ∑ k, A.w k * b = b := by
  rw [← Finset.sum_mul,A.total,one_mul]

theorem even (u : ℝ) : A.zero |u| ↔ A.zero u := by
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h]
  · simp only [zero,abs_of_nonpos h,neg_mul,cos_neg]

theorem exists_pos {u : ℝ} (hu : A.zero u) : ∃ k, 0 < A.y k := by
  by_contra! h
  have z (k) := (A.lo k).antisymm (h k)
  simp [zero,← z,A.total] at hu

theorem spacing {u : ℝ} (hp : 0 < u) (hu : A.zero u) : 1 ≤ u := by
  by_contra! h
  obtain ⟨k,_⟩ := A.exists_pos hu
  have c (j) : 0 < cos (u * A.y j) := by
    apply cos_pos_of_mem_Ioo
    have q := mul_nonneg hp.le (A.lo j)
    have m := mul_le_mul_of_nonneg_left (A.hi j) hp.le
    constructor <;> nlinarith [pi_pos]
  have b : 0 < ∑ i, A.w i * cos (u * A.y i) := sum_pos (fun i _ => mul_pos (A.pos i) (c i))
    (show (univ : Finset K).Nonempty from ⟨k,mem_univ k⟩)
  exact b.ne' hu

theorem decrease {u v : ℝ} (hp : 0 < u) (hu : A.zero u)
    (hv : A.zero v) (h : u < v) (hb : v ≤ 2) : False := by
  obtain ⟨k,hk⟩ := A.exists_pos hu
  have endpt (j) : v * A.y j ≤ π := by
    nlinarith [mul_le_mul_of_nonneg_right hb (A.lo j),A.hi j]
  have small (j) := mul_nonneg hp.le (A.lo j)
  have b : (∑ j, A.w j * cos (v * A.y j)) < ∑ j, A.w j * cos (u * A.y j) := by
    refine sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left
      (cos_le_cos_of_nonneg_of_le_pi (small j) (endpt j)
        (mul_le_mul_of_nonneg_right h.le (A.lo j))) (A.pos j).le) ?_
    exact ⟨k,mem_univ _,mul_lt_mul_of_pos_left (cos_lt_cos_of_nonneg_of_le_pi
      (small k) (endpt k) (mul_lt_mul_of_pos_right h hk)) (A.pos k)⟩
  unfold zero at hu hv
  linarith

end Dates

end
end ClockStationary
