import ModularTime.Reciprocal

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Ambient
variable {p B s : ℝ} {x q u d : I → ℝ}

omit [DecidableEq I] in
theorem halfturn (l : ∀ i, 0 ≤ x i) (h : ∀ i, 0 ≤ q i)
    (n : ∑ i, q i = 1) (f : null x q) : ∃ i, π ≤ x i := by
  by_contra! v
  have e := (null_phase f).2
  have t := (sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (h i) (sin_nonneg_of_nonneg_of_le_pi (l i) (v i).le))).mp e
  have y : mean x q = 0 := by
    apply sum_eq_zero
    intro i k
    rcases (l i).eq_or_lt with g|g
    · rw [← g,mul_zero]
    rw [(mul_eq_zero.mp (t i k)).resolve_right
      (sin_pos_of_pos_of_lt_pi g (v i)).ne',zero_mul]
  exact (pi_div_two_pos.trans_le (mean_ge l h n f)).ne' y

omit [DecidableEq I] in
theorem strict_price (z : 0 < s) (l : ∀ i, 0 ≤ x i)
    (a : ∀ i, energy x s i < B) (h : ∀ i, 0 ≤ q i)
    (n : ∑ i, q i = 1) (f : null x q) :
    π/2 < (B-π)*(B*capital (energy x s) q B-1) := by
  obtain ⟨j,v⟩ := halfturn l h n f
  have e : π < B := v.trans_lt ((lt_add_of_pos_left _ z).trans (a j))
  let g := fun t => π/2*(1-cos t)-B/(B-π)*sin t
  have k (i) : g (x i) < (B-π)*(B/(B-energy x s i)-1) := by
    have u : x i < energy x s i := lt_add_of_pos_left _ z
    have r := u.trans (a i)
    have y : g (x i) ≤ (B-π)*(x i/(B-x i)) :=
      (le_total (x i) π).elim (low e (l i)) (fun m => high e m r)
    apply lt_of_le_of_lt y
    apply mul_lt_mul_of_pos_left _ (sub_pos.mpr e)
    have b : x i/(B-x i) = B/(B-x i)-1 := by
      have w := sub_pos.mpr r
      field_simp
      ring
    rw [b]
    exact sub_lt_sub_right (div_lt_div_of_pos_left (pi_pos.trans e)
      (sub_pos.mpr (a i)) (by linarith)) _
  obtain ⟨i,m⟩ : ∃ i, 0 < q i := by
    by_contra! y
    exact one_pos.not_ge (n ▸ (sum_nonpos (s := univ) (fun i _ => y i)))
  have t := sum_lt_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (k i).le (h i))
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left (k i) m⟩
  have y (i) : q i * g (x i) =
      π/2*q i-π/2*(q i*cos (x i))-B/(B-π)*(q i*sin (x i)) := by unfold g;ring
  have w (i) : q i*((B-π)*(B/(B-energy x s i)-1)) =
      (B-π)*(B*(q i/(B-energy x s i))-q i) := by simp only [div_eq_mul_inv];ring
  obtain ⟨b,c⟩ := null_phase f
  simpa only [y,w,sum_sub_distrib,← mul_sum,n,b,c,mul_one,mul_zero,sub_zero,capital] using t

omit [DecidableEq I] in
theorem minimum (u : 0 < p) (w : p < 1) (z : 0 < s) (l : ∀ i, 0 ≤ x i)
    (a : ∀ i, energy x s i < B) (h : cap (energy x s) d p B)
    (n : ∑ i, pops d i = 1) (f : null x (pops d)) :
    π + p*π/(2*(1-p)) < B := by
  have g (i) : 0 ≤ pops d i := sq_nonneg _
  obtain ⟨j,v⟩ := halfturn l g n f
  have e : π < B := v.trans_lt ((lt_add_of_pos_left _ z).trans (a j))
  have m := mul_lt_mul_of_pos_left (strict_price z l a g n f) u
  have t := mul_le_mul_of_nonneg_left (needed a h) (sub_nonneg.mpr e.le)
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by linarith : 0 < 2*(1-p))]
  linarith

end Ambient

end Bandwidth

end ModularTime.Krylov
end
