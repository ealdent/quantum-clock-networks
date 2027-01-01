import ModularTime.AreaEarlySqueeze

/-! Saturation of the budget threshold by one radial substitution. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Filter Topology Cov WKB
set_option maxHeartbeats 1150000

def firstSubstitution (t E : ℝ) (n : ℕ) :=
  let H := moment transported (productAt t n)
  if n = 0 then oriented H (instantaneous 1 t) E 1 else H

variable {t E : ℝ}

theorem ground_at (t : ℝ) :
    (moment transported t).loss (instantaneous 1 t) = transported.excess t := by
  rw [← instantaneous_cost,loss,Cov.symm]
  rfl

theorem first_physical (ht : 0 < t) (hE : 0 ≤ E) :
    (∀ n, (firstSubstitution t E n).ground) ∧ HasSum (fee t (firstSubstitution t E)) E := by
  have hu := oriented_exact (transported_ground ht) (instantaneous_ground 1 t)
    ((ground_at t).symm ▸ ground_gap_pos ht) hE (show (1:ℝ)^2=1 by norm_num)
  constructor
  · intro n
    by_cases h : n = 0
    · subst n
      simpa [firstSubstitution,productAt] using hu.1
    simpa only [firstSubstitution,if_neg h] using transported_ground (product_pos ht n)
  have he : fee t (firstSubstitution t E) = fun n => if n = 0 then E else 0 := by
    funext n
    by_cases h : n = 0
    · subst n
      simpa [fee,firstSubstitution,productAt] using hu.2.1
    simp only [fee,firstSubstitution,if_neg h,loss,self (transported_ground (product_pos ht n)),
      sub_self,mul_zero]
  rw [he]
  simpa [eq_comm] using hasSum_ite_eq (0:ℕ) E

theorem first_energy (ht : 0 < t) (hE : 0 ≤ E) :
    surface t*E ≤ scaledEnergy t (firstSubstitution t E)-vacuumSum t := by
  let V := firstSubstitution t E
  have ha := first_physical ht hE
  have hg := (energy_precise ht (fun n => (ha.1 n).phys)
    ha.2.summable ha.2.tsum_eq.le).1
  have hf := (vacuum_series ht).summable
  change surface t*E ≤ (∑' n, energyCell t V n)-(∑' n, vacuumCell t n)
  rw [← hg.tsum_sub hf,tsum_eq_single 0]
  · have he := (oriented_exact (transported_ground ht) (instantaneous_ground 1 t)
      ((ground_at t).symm ▸ ground_gap_pos ht) hE (show (1:ℝ)^2=1 by norm_num)).2.2
    rw [ground_at t] at he
    let c := transported.excess t
    have hc : 0 < c := ground_gap_pos ht
    have hm : c*E ≤ √(c*(c+4))*√(E*(E+4)) := by
      rw [← Real.sqrt_mul (by positivity)]
      apply le_sqrt_of_sq_le
      rw [mul_pow,sq c,sq E]
      gcongr <;> linarith
    have hx := mul_le_mul_of_nonneg_left hm (cost_pos ht 0).le
    simp only [energyCell,firstSubstitution,if_true,vacuum_cell,productAt,Nat.cast_zero,
      zero_add,one_mul,he,scaleCost,surface,density,frequency]
    simp only [scaleCost,productAt,Nat.cast_zero,zero_add,one_mul,frequency,c] at hx
    have h := mul_nonneg (cost_pos ht 0).le hE
    simp only [scaleCost,productAt,Nat.cast_zero,zero_add,one_mul,frequency] at h
    linarith only [hx,h]
  intro n hn
  simp only [energyCell,firstSubstitution,if_neg hn,instantaneous_cost,vacuum_cell,sub_self]

end ModularTime.Gowdy.Early
