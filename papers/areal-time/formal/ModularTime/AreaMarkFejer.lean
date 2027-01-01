import ModularTime.AreaMarkPoint

/-! Fejér randomization preserves the transported matrix while
multiplying each output entry by the fraction of aligned windows
containing both marks. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Marks
open Real Finset MeasureTheory Read
set_option maxHeartbeats 1300000

theorem row_count (n k : ℕ) (i : Fin n) :
    (∑ j : Fin n, if (k:ℤ)+delta i j = 0 then (1:ℂ) else 0) =
      if i.val < n-k then 1 else 0 := by
  unfold delta
  rw [Fin.sum_univ_eq_sum_range (fun j => if (k:ℤ)+(i.val-j:ℤ) = 0 then (1:ℂ) else 0)]
  have he (j : ℕ) : (k:ℤ)+(i.val-j:ℤ) = 0 ↔ k+i.val = j := by omega
  simp only [he,sum_ite_eq,mem_range,show k+i.val < n ↔ i.val < n-k by omega]

theorem window_count (n k : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, if (k:ℤ)+delta i j = 0 then (1:ℂ) else 0) =
      ((n-k : ℕ) : ℂ) := by
  simp_rw [row_count]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < n-k then (1:ℂ) else 0)]
  rw [← sum_filter]
  have he : {i ∈ range n | i < n-k} = range (n-k) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [he]
  simp

theorem fejer_coefficient (n k : ℕ) :
    (∫ t, harmonic k t * (fejer n t : ℂ) ∂circle) = ((n-k : ℕ) : ℂ) := by
  simp_rw [fejer_character,mul_sum,harmonic_add]
  rw [← window_count n k]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ =>
    circle_int (harmonic_cont _))]
  apply sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => circle_int (harmonic_cont _))]
  simp_rw [harmonic_mean]

theorem blurred_entry (n k : ℕ) (θ : ℝ) (z : ℂ) :
    (∫ t, harmonic k (θ+t) * (fejer n t : ℂ) * z ∂circle) =
      ((n-k : ℕ) : ℂ) * (harmonic k θ * z) := by
  have he (t : ℝ) : harmonic k (θ+t) = harmonic k θ * harmonic k t := by
    simp only [harmonic,mul_add,Grid.rotate_add]
  simp_rw [he,mul_assoc]
  rw [integral_const_mul]
  simp_rw [← mul_assoc]
  rw [integral_mul_const,fejer_coefficient]
  ring

end ModularTime.Gowdy.HistoryReader.Marks
