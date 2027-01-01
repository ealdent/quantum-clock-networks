import ModularTime.AreaDateDenominator
import ModularTime.AreaDateBarrier

/-! One bound uniform in the test frequency. It remains valid when the desired
cosine would vanish at or before the next point outside the accepted window. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

variable {b d : ℝ} {N n : ℕ} {E : Type*} [NormedAddCommGroup E] {v : ℕ → E}

theorem coefficient (hd : d ∈ interiorBand) (b : ℝ) :
    d^2*(cos b^2-sin d^2) ≤ sin d^2*cos b^2 := by
  have hs := pow_le_pow_left₀ (mul_nonneg hd.1.le (cosine_pos hd).le)
    (mul_cos_bound hd) 2
  have hb : cos b^2-sin d^2 ≤ cos d^2*cos b^2 := by
    linarith only [congrArg (cos b^2 * ·) (sin_sq_add_cos_sq d),
      congrArg (sin d^2 * ·) (sin_sq_add_cos_sq b),sq_nonneg (sin b*sin d)]
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg d),
    mul_le_mul_of_nonneg_right hs (sq_nonneg (cos b))]

theorem all_frequencies (hb : b ∈ interiorBand) (hd : d ∈ interiorBand)
    (hn : d*N=b) (h0 : v 0=0) (hf : v (n+1)=0) (k : ℕ) :
    4*d^2*cos d^2*hit n k N v ≤
      4*d^2*sin b^2*mass n v + cos b^2*difference n v := by
  have hh : 0 ≤ difference n v := sum_nonneg fun _ _ => sq_nonneg _
  rcases lt_or_ge (b+d) (π/2) with h|h
  · have he := difference_test hb.1 hd.1 h hn h0 hf k
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (sine_pos hd))
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg d),
      mul_le_mul_of_nonneg_right (coefficient hd b) hh]
  have hs : cos d ≤ sin b := by
    rw [← cos_pi_div_two_sub b]
    exact antitoneOn_cos ⟨by linarith [hb.2],by linarith [hb.1,pi_pos]⟩
      ⟨hd.1.le,by linarith [hd.2,pi_pos]⟩ (by linarith)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (cosine_pos hd).le hs 2) (by positivity)) (hit_bounds n k N v).2
    (hit_bounds n k N v).1 (by positivity)).trans (le_add_of_nonneg_right
      (mul_nonneg (sq_nonneg _) hh))

def factorN (N : ℕ) := cos (π/2/N)^2

theorem mesh_factor (hb : b ∈ interiorBand) (hN : 0 < N) :
    b/N ∈ interiorBand ∧ factorN N ≤ cos (b/N)^2 := by
  have hp := left_pos hb
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn' : 0 < (N:ℝ) := by linarith
  have hx : 0 < b/(N:ℝ) := by positivity
  have hy := div_lt_div_of_pos_right hb.2 hn'
  have hz := div_le_self (half_pos pi_pos).le hn
  refine ⟨⟨hx,hy.trans_le hz⟩,?_⟩
  have hu : 0 ≤ π/2/N := by positivity
  have h1 := cos_nonneg_of_mem_Icc (x:=π/2/N) ⟨by linarith [pi_pos],hz⟩
  exact pow_le_pow_left₀ h1 (antitoneOn_cos
    ⟨hx.le,by linarith [pi_pos]⟩ ⟨hu,by linarith [pi_pos]⟩ hy.le) 2

theorem grid_window (hb : b ∈ interiorBand) (hN : 0 < N)
    (h0 : v 0=0) (hf : v (n+1)=0) (k : ℕ) :
    scaleSq b * (factorN N*hit n k N v) ≤
      scaleSq b * sin b^2*mass n v + (N:ℝ)^2/4*difference n v := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  obtain ⟨hd,hm⟩ := mesh_factor hb hN
  have he := all_frequencies hb hd (div_mul_cancel₀ _ hn.ne') h0 hf k
  have ht := mul_le_mul_of_nonneg_right hm (hit_bounds n k N v).1
  have hc := cosine_pos hb
  unfold scaleSq
  field_simp at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_left ht (sq_nonneg b)]

end ModularTime.Gowdy.HistoryReader.Date
