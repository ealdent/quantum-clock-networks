import ModularTime.AreaSineBand

/-! The whole weighted frequency band, including phase coincidences.
The constants do not depend on the upper cutoff or the separation. -/
noncomputable section
namespace ModularTime.Gowdy.History
open Real Finset
set_option maxHeartbeats 1050000

def band (b : ℝ) (J N : ℕ) (f : ℕ → ℝ) := ∑ j ∈ Icc J N, (j:ℝ)^b*f j
def charge (b : ℝ) (J : ℕ) := 512*(1+2^|b|) + (8*(J:ℝ))^2

variable {δ : ℝ} {h J N : ℕ}

theorem reindex (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (hs : ∀ j ∈ Icc J N, 1 < j*δ → J ≤ j-h ∧ h ≤ j) :
    (∑ j ∈ Icc J N, if 1 < j*δ then f (j-h) else 0) ≤ ∑ j ∈ Icc J N, f j := by
  let s := (Icc J N).filter (fun j : ℕ => 1 < j*δ)
  have hh (j : ℕ) (hj : j ∈ s) : J ≤ j-h ∧ h ≤ j :=
    hs j (mem_filter.mp hj).1 (mem_filter.mp hj).2
  have hi : Set.InjOn (fun j => j-h) ↑s := by
    intro i hi j hj he
    have := hh i hi
    have := hh j hj
    dsimp only at he
    omega
  have hu : s.image (fun j => j-h) ⊆ Icc J N := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr ⟨(hh j hj).1,(Nat.sub_le _ _).trans (mem_Icc.mp (mem_filter.mp hj).1).2⟩
  have ht := sum_le_sum_of_subset_of_nonneg (f:=f) hu (fun i _ _ => hf i)
  rw [sum_image hi] at ht
  rw [← sum_filter]
  exact ht

theorem small_band (b : ℝ) (hJ : 0 < J) (hd : 0 < δ) (hjd : J*δ ≤ 1/4)
    (hl : 1/8 ≤ h*δ) (hu : h*δ ≤ 1/4) (N : ℕ) :
    band b J N (kernel δ) ≤ 512*(1+2^|b|)*band b J N (wave δ) := by
  let f := fun j : ℕ => (j:ℝ)^b*wave δ j
  have hf (j : ℕ) : 0 ≤ f j := mul_nonneg (by positivity) (wave_nn _ _)
  have hz (j : ℕ) (h1 : 1 < j*δ) := step hd hjd hl hu h1
  have he := reindex (J:=J) (N:=N) (h:=h) (δ:=δ) f hf (by
    intro j _ h1
    have := hz j h1
    exact ⟨this.1,by omega⟩)
  have hm (j : ℕ) (hj : j ∈ Icc J N) : (j:ℝ)^b * kernel δ j ≤
      512*f j + (512*2^|b|)*(if 1 < j*δ then f (j-h) else 0) := by
    have hp : 0 < j := hJ.trans_le (mem_Icc.mp hj).1
    have hw : 0 ≤ (j:ℝ)^b := by positivity
    split_ifs with h1
    · have h2 := (min_le_left 1 (((j:ℝ)*δ)^2)).trans (hz j h1).2.2
      have h3 := mul_le_mul_of_nonneg_right (weight_move hp (hz j h1).2.1 b) (wave_nn δ (j-h))
      unfold f kernel
      linarith only [mul_le_mul_of_nonneg_left h2 hw,h3]
    · have h2 : kernel δ j ≤ 512*wave δ j := by
        apply le_trans (min_le_right _ _)
        unfold wave
        linarith only [small_sin (by positivity) (le_of_not_gt h1),sq_nonneg δ,
          sq_nonneg (sin (j*δ))]
      unfold f
      linarith only [mul_le_mul_of_nonneg_left h2 hw]
  apply le_trans (sum_le_sum hm)
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have ht := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (512:ℝ)*(2:ℝ)^|b|)
  change _ ≤ 512*(1+2^|b|) * ∑ j ∈ Icc J N, f j
  linarith only [ht]

theorem full_band (b : ℝ) (hJ : 0 < J) (hd : 0 ≤ δ) (N : ℕ) :
    band b J N (kernel δ) ≤ charge b J*band b J N (wave δ) := by
  rcases hd.eq_or_lt with rfl | hd
  · simp [band,kernel,wave]
  rcases le_total 1 (8*(J:ℝ)*δ) with h|h
  · unfold band
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    have hh : 1 ≤ (8*(J:ℝ))^2 * wave δ j := by
      have ht := pow_le_pow_left₀ (by norm_num) h 2
      rw [mul_pow] at ht
      unfold wave
      linarith only [ht,mul_nonneg (sq_nonneg (8*(J:ℝ))) (sq_nonneg (sin (j*δ)))]
    have hu : kernel δ j ≤ charge b J * wave δ j :=
      (min_le_left _ _).trans (hh.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (wave_nn _ _)))
    exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (j:ℝ)^b)).trans_eq (by ring)
  have hj : 1 ≤ (J:ℝ) := by exact_mod_cast hJ
  obtain ⟨k,hl,hu⟩ := offset hd (by linarith only [h,mul_le_mul_of_nonneg_right hj hd.le])
  exact (small_band b hJ hd (by linarith) hl hu N).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _))
      (sum_nonneg (fun i _ => mul_nonneg (by positivity) (wave_nn _ _))))

end ModularTime.Gowdy.History
