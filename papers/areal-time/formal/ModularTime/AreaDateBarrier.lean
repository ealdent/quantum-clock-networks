import ModularTime.AreaDateEdge

/-! The exact two-level potential and the constant on the two exterior rays. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

variable {b d : ℝ} {N : ℕ}

theorem edge_law (hb : 0 < b) (hd : 0 < d) (ha : b+d < π/2)
    (hn : d*N=b) (k i : ℕ) :
    2-1/edge b d k i-edge b d k (i+1) =
      if k ≤ i ∧ i < k+N then 4*(sin d)^2 else -barrier b d := by
  split
  next hi =>
    have h := edge_positive hb hd ha k i
    rw [edge_in hd hn hi.1 hi.2.le,ratio] at h
    have hc : cos (2*d*((i:ℝ)-k)-b+d) ≠ 0 := by
      intro hx
      rw [hx,zero_div] at h
      exact lt_irrefl _ h
    rw [edge_in hd hn hi.1 hi.2.le,edge_in hd hn (by omega : k ≤ i+1) hi.2,
      show 2*d*(((i+1:ℕ):ℝ)-k)-b=2*d*((i:ℝ)-k)-b+2*d by push_cast; ring,
      sub_sub,ratio_add d _ hc,cos_two_mul]
    linarith only [sin_sq_add_cos_sq d]
  next hi =>
    rcases lt_or_ge i k with h|h
    · rw [edge_before b hd h.le,edge_before b hd h,one_div_one_div,barrier]
      ring
    · have hh : k+N ≤ i := by omega
      rw [edge_after hd hb hn hh,edge_after hd hb hn (by omega : k+N ≤ i+1),barrier]
      ring

theorem cos_product (b d : ℝ) :
    cos (b+d)*cos (b-d) = (cos b)^2-(sin d)^2 := by
  rw [cos_add,cos_sub]
  linear_combination (cos b)^2*sin_sq_add_cos_sq d - (sin d)^2*sin_sq_add_cos_sq b

theorem product_pos (hb : 0 < b) (hd : 0 < d) (ha : b+d < π/2) :
    0 < (cos b)^2-(sin d)^2 := by
  obtain ⟨h1,h2⟩ := cos_pair (Set.right_mem_Icc.mpr (show -b ≤ b by linarith)) hd ha
  rw [← cos_product]
  exact mul_pos h1 h2

theorem exterior (hb : 0 < b) (hd : 0 < d) (ha : b+d < π/2) :
    ((cos b)^2-(sin d)^2)*barrier b d = 4*(sin b)^2*(sin d)^2 := by
  obtain ⟨h1,h2⟩ := cos_pair (Set.right_mem_Icc.mpr (show -b ≤ b by linarith)) hd ha
  rw [← cos_product,barrier,ratio,one_div,inv_div]
  calc
    _ = (cos (b+d)-cos (b-d))^2 := by field_simp; ring
    _ = _ := by rw [cos_add,cos_sub]; ring

theorem difference_test {E : Type*} [NormedAddCommGroup E] {v : ℕ → E} {n : ℕ}
    (hb : 0 < b) (hd : 0 < d) (ha : b+d < π/2) (hn : d*N=b)
    (h0 : v 0=0) (hf : v (n+1)=0) (k : ℕ) :
    4*sin d^2*cos d^2*hit n k N v ≤
      4*sin d^2*sin b^2*mass n v+(cos b^2-sin d^2)*difference n v := by
  have he := finite_clip (edge_positive hb hd ha k) h0 hf (edge_law hb hd ha hn k)
  have ht := mul_le_mul_of_nonneg_left he (product_pos hb hd ha).le
  have hm : (cos b^2-sin d^2)*(barrier b d+4*sin d^2)=4*sin d^2*cos d^2 := by
    rw [mul_add,exterior hb hd ha]
    linarith only [congrArg (4*sin d^2 * ·) (sin_sq_add_cos_sq b),
      congrArg (4*sin d^2 * ·) (sin_sq_add_cos_sq d)]
  rw [← mul_assoc,hm,mul_add,← mul_assoc,exterior hb hd ha] at ht
  linarith only [ht]

end ModularTime.Gowdy.HistoryReader.Date
