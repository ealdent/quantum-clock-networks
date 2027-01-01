import ModularTime.AreaClockReliability

/-! The bandwidth that resolves a fixed separation can be rescaled for
the upper test at y. For s equal to zero, one or two the same proof
covers all four resource restrictions. The critical case in which
the signal sum is logarithmic uses the unscaled bandwidth. -/
noncomputable section
namespace ModularTime.Gowdy.Diagnostic
open Real
set_option maxHeartbeats 1100000
variable {k y p r s : ℝ}

theorem rescaled_band (hk : 1 ≤ k) (hr : 0 < r) (hp : r ≤ p)
    (hy : 1 ≤ y) (hu : y ≤ k^(p-r)) :
    ∃ n : ℝ, 1 ≤ n ∧ n ≤ k ∧
      (∀ s : ℝ, 0 ≤ s → n^(p+s) ≤ y*k^(r+s)) ∧
      n^(p-r)/y = (k^(p-r)/y)^(r/p) := by
  have h0 := zero_lt_one.trans_le hk
  have h1 := zero_lt_one.trans_le hy
  have h2 := hr.trans_le hp
  let t := y / k^(p-r)
  let d := t^(1/p)
  have ht : 0 < t := by unfold t; positivity
  have hd : 0 < d := by unfold d; positivity
  have hl : d ≤ 1 :=
    Real.rpow_le_one ht.le ((div_le_one (by positivity)).mpr hu) (by positivity)
  have hd' : d^p = t := by
    unfold d
    rw [← Real.rpow_mul ht.le,one_div_mul_cancel h2.ne',Real.rpow_one]
  have he : (k*d)^p = y*k^r := by
    rw [Real.mul_rpow h0.le hd.le,hd']
    unfold t
    rw [Real.rpow_sub h0]
    field_simp
  refine ⟨k*d,?_,mul_le_of_le_one_right h0.le hl,?_,?_⟩
  · by_contra! h
    have h3 := Real.rpow_lt_rpow (mul_pos h0 hd).le h h2
    rw [he,Real.one_rpow] at h3
    exact not_le.mpr h3 (one_le_mul_of_one_le_of_one_le hy (one_le_rpow hk hr.le))
  · intro s hs
    rw [Real.rpow_add (mul_pos h0 hd),he,Real.rpow_add h0,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_pos h0 hd).le (mul_le_of_le_one_right h0.le hl) hs)
      (by positivity)) h1.le
  · rw [Real.rpow_sub (mul_pos h0 hd),he,Real.mul_rpow h0.le hd.le]
    have hh : d^r = t^(r/p) := by
      unfold d
      rw [← Real.rpow_mul ht.le]
      ring_nf
    rw [hh,show k^(p-r)/y = t⁻¹ by unfold t; rw [inv_div],
      Real.inv_rpow ht.le]
    field_simp

end ModularTime.Gowdy.Diagnostic
