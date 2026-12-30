import ModularTime.LatePairing

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology


variable {z : SeqR} {j k : ℕ}

theorem cancel_pair (j k : ℕ) (z : SeqR) :
    |sin (shifted z k)-sin (shifted z k/2)*cos (freq j/2)| ≤
    3/2*|z k| := by
  have g := sin_change (shifted z k) (freq k)
  have f := sin_change (shifted z k/2) (freq k/2)
  rw [freq_sin,sub_zero,show shifted z k - freq k=z k by unfold shifted; ring] at g
  rw [half_sin,sub_zero,show shifted z k/2 - freq k/2=z k/2 by unfold shifted; ring,
    abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at f
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  linarith [mul_le_of_le_one_right (abs_nonneg (sin (shifted z k/2))) (abs_cos_le_one (freq j/2))]

theorem Narrow.pair (h : Narrow z) (e : j ≠ k) :
    |entry z j k| ≤ (1/32) / ((idx k+idx j)*|idx j-idx k|) := by
  have g := lt_of_lt_of_le zero_lt_one (idx_gap e)
  have p := pi_pos.trans_le (h.tail k)
  have jp := idx_pos j
  have kp := idx_pos k
  have ep := freq_pos j
  have hp : 0 < |shifted z k - freq j| := abs_pos.mpr (sub_ne_zero.mpr (h.away e))
  rw [entry,if_neg e.symm,sub_zero,coef_tone _ _ p (h.away e),abs_div,abs_mul,
    abs_of_pos (by positivity : 0 < 4*shifted z k),abs_mul,abs_of_pos (add_pos p ep)]
  have d : 6.24^2 * ((idx k+idx j)*|idx j-idx k|) ≤
      (shifted z k+freq j)*|shifted z k-freq j| := by
    rw [show 6.24^2 * ((idx k+idx j)*|idx j-idx k|) =
      (6.24*(idx k+idx j))*(6.24*|idx j-idx k|) by ring]
    exact mul_le_mul (by linarith [h.lower k,freq_lo j]) (h.far e)
      (by positivity) (by positivity)
  have n := (cancel_pair j k z).trans (mul_le_mul_of_nonneg_left (h k) (by norm_num))
  have v := mul_le_mul (mul_le_mul_of_nonneg_left (h.upper k) (show (0:ℝ) ≤ 4 by norm_num))
    n (abs_nonneg _) (by positivity)
  refine (div_le_div_of_nonneg_right v (by positivity)).trans ?_
  rw [show 4*(6.32*idx k)*(3/2*(1/32/idx k)) = 37.92/32 by field_simp; ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_pos (add_pos kp jp) g]

theorem fraction_gap (e : j ≠ k) :
    inv2 k / ((idx k+idx j)*|idx j-idx k|) ≤ inv2 j * (inv2 k + gap2 j k) := by
  have p := idx_pos k
  have q := idx_pos j
  have v : |idx j-idx k| ≤ idx k+idx j :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  have g := lt_of_lt_of_le zero_lt_one (idx_gap e)
  have t : idx j ^ 2 ≤ (idx k+idx j)*|idx j-idx k| + idx k ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (idx j-idx k)) (add_pos p q).le]
  have l := mul_le_mul_of_nonneg_right t g.le
  have m := mul_le_mul_of_nonneg_right v (sq_nonneg (idx k))
  unfold inv2 gap2
  rw [← sq_abs (idx j-idx k)]
  field_simp
  linarith

theorem Narrow.row (h : Narrow z) (j k : ℕ) :
    inv2 k * |entry z j k| ≤ inv2 j/32 *
     (inv2 k + gap2 j k + if k = j then 2 else 0) := by
  have v := inv2_pos j
  by_cases e : k = j
  · subst k
    rw [entry,if_pos rfl,if_pos rfl,gap2,sub_self,zero_pow (by decide : 2 ≠ 0),div_zero]
    have y := (same j (z j)).trans (mul_le_mul_of_nonneg_left (h.small j) (by norm_num))
    unfold shifted
    nlinarith [mul_le_mul_of_nonneg_left y v.le]
  rw [if_neg e,add_zero]
  refine (mul_le_mul_of_nonneg_left (h.pair (Ne.symm e)) (inv2_pos k).le).trans ?_
  have d := fraction_gap (Ne.symm e)
  rw [← mul_div_assoc,show inv2 k * (1/32)=inv2 k / 32 by ring,div_right_comm]
  exact (div_le_div_of_nonneg_right d (show (0:ℝ) ≤ 32 by norm_num)).trans_eq (by ring)

end ModularTime.Alarm

