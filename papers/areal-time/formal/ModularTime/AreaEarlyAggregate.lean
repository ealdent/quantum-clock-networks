import ModularTime.AreaEarlyEnergySum

/-! A countable marginal comparison. No tensor product or probability
law on modes is assumed. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set Filter Topology
set_option maxHeartbeats 1100000

theorem aggregate {b E S : ℝ} {g f s e : ℕ → ℝ}
    (hb : 0 ≤ b) (hf : Summable f) (hs : ∀ n, 0 ≤ s n) (he : ∀ n, 0 ≤ e n)
    (hs' : HasSum s S) (he' : Summable e) (hE : (∑' n, e n) ≤ E)
    (h : ∀ n, |g n-f n| ≤ b*e n+√(s n)*√(e n)) :
    Summable g ∧ |(∑' n, g n)-(∑' n, f n)| ≤ b*E+√S*√E := by
  have hh (N : ℕ) :
      ∑ i ∈ Finset.range N, ‖(g-f) i‖ ≤ b*E+√S*√E := by
    let u := Finset.range N
    have hl := (he'.sum_le_tsum u (fun i _ => he i)).trans hE
    have hu := hs'.summable.sum_le_tsum u (fun i _ => hs i)
    rw [hs'.tsum_eq] at hu
    calc
      _ ≤ ∑ i ∈ u, (b*e i+√(s i)*√(e i)) :=
        Finset.sum_le_sum (fun i _ => by rw [norm_eq_abs];exact h i)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left hl hb)
          ((Real.sum_sqrt_mul_sqrt_le u hs he).trans (mul_le_mul (sqrt_le_sqrt hu)
            (sqrt_le_sqrt hl) (sqrt_nonneg _) (sqrt_nonneg _)))
  have hd := summable_of_sum_range_le (fun i => norm_nonneg ((g-f) i)) hh
  have hd' := summable_norm_iff.mp hd
  have hg : Summable g := by simpa only [Pi.sub_apply,sub_add_cancel] using hd'.add hf
  refine ⟨hg,?_⟩
  rw [← hg.tsum_sub hf,← norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hd).trans (hd.tsum_le_of_sum_range_le hh)

theorem charge_angular {b c e y j m : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e)
    (hy : 0 < y) (hj : 0 < j) (hm : y*(c+2) ≤ m*j)
    (h : |b-c| ≤ (c+2)*e+√(c*(c+4))*√e) :
    |y*b-y*c| ≤ m*(j*e)+√(y^2*c*(c+4)/j)*√(j*e) := by
  have hq : √(y^2*c*(c+4)/j)*√(j*e) = y*(√(c*(c+4))*√e) := by
    rw [← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity),
      ← sqrt_sq hy.le,← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    rw [sqrt_sq hy.le]
    field_simp
  rw [hq,← mul_sub,abs_mul,abs_of_pos hy]
  exact (mul_le_mul_of_nonneg_left h hy.le).trans (by
    rw [mul_add,← mul_assoc y (c+2),← mul_assoc m]
    exact add_le_add (mul_le_mul_of_nonneg_right hm he) le_rfl)

theorem charge_coarse {y c j m : ℝ} (hy : 0 < y) (hc : 0 ≤ c) (hj : 0 < j)
    (hm : y*(c+2) ≤ m*j) : y^2*c*(c+4)/j ≤ 2*m*(y*c) := by
  rw [div_le_iff₀ hj]
  linarith only [mul_le_mul_of_nonneg_left hm (mul_nonneg hy.le hc),
    mul_nonneg (sq_nonneg y) (sq_nonneg c)]

end ModularTime.Gowdy.Early
