import GowdyPhaseBound

/-! # Inverse-area phase correction and extraction from a squared transfer -/
noncomputable section
namespace ADM.Gowdy.Endpoints
open UV Real Filter Set
open scoped Interval Topology
set_option maxHeartbeats 1080000

variable {k s t m : ℝ}

theorem cost_mono (m : ℝ) {u : ℝ} (hu : u ∈ uIcc s t) :
    firstCost m s u ≤ firstCost m s t := by
  have h := Real.dist_left_le_of_mem_uIcc hu
  rw [dist_comm s u,dist_comm s t,Real.dist_eq,Real.dist_eq] at h
  exact div_le_div_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h (size_pos m).le)) (by positivity)

theorem residual_bound (hk : 1 ≤ k) (hm : 0 < m) (hs : m ≤ s) (ht : m ≤ t) :
    ‖residual k s t‖ ≤ (firstCost m s t / (8*m^2) * |t-s|) / k := by
  have hp := zero_lt_one.trans_le hk
  have hlow (u : ℝ) (hu : u ∈ uIcc s t) : m ≤ u := (le_min hs ht).trans hu.1
  have hd (u : ℝ) (hu : u ∈ uIcc s t) := residual_deriv hp s (hm.trans_le (hlow u hu))
  have hb (u : ℝ) (hu : u ∈ uIcc s t) :
      ‖deriv (residual k s) u‖ ≤ firstCost m s t / k / (8*m^2) := by
    have hl := hlow u hu
    have hu' := hm.trans_le hl
    rw [(hd u hu).deriv,norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,
      show (8:ℂ)*(u:ℂ)^2 = ((8*u^2:ℝ):ℂ) by norm_cast,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 8*u^2)]
    exact div_le_div₀ (div_nonneg (first_nonneg _ _ _) hp.le)
      ((first_bound hk hm hs hl).trans (div_le_div_of_nonneg_right (cost_mono m hu) hp.le))
      (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hl 2) (by norm_num))
  have h := (convex_uIcc s t).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hd u hu).differentiableAt) hb (x := s) left_mem_uIcc (y := t) right_mem_uIcc
  have h0 : residual k s s = 0 := by simp [residual,delay,start hp (hm.trans_le hs)]
  rw [h0,sub_zero,Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

theorem wave_limit (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun n => wave (freq n) s t) atTop (𝓝 1) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [dist_eq_norm]
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => first_bound (freq_ge n) (lt_min hs ht) (min_le_left _ _) (min_le_right _ _))
    (tendsto_const_nhds.div_atTop freq_tendsto)

theorem phase_limit (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun n => (freq n:ℂ) * (wave (freq n) s t - 1)) atTop
      (𝓝 (-Complex.I*(delay s t:ℂ))) := by
  have hm := lt_min hs ht
  have h₁ : Tendsto (fun n => residual (freq n) s t) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ => norm_nonneg _)
      (fun n => residual_bound (freq_ge n) hm (min_le_left _ _) (min_le_right _ _))
      (tendsto_const_nhds.div_atTop freq_tendsto)
  have h₂ : Tendsto (fun n => (freq n:ℂ) * (wave (freq n) s t-slow (freq n) s t))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      ((tendsto_const_nhds (x := 1/(8*(min s t)^2))).div_atTop freq_tendsto)
    have hp := freq_pos n
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    refine (mul_le_mul_of_nonneg_left (beta_estimate hp hm
      (min_le_left _ _) (min_le_right _ _)) hp.le).trans_eq ?_
    field_simp
  have hh := (h₁.add h₂).sub_const (Complex.I*(delay s t:ℂ))
  rw [zero_add,zero_sub,← neg_mul] at hh
  refine hh.congr fun n => ?_
  dsimp only [residual]
  ring

theorem square_limit (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun n => (freq n:ℂ) * (wave (freq n) s t ^ 2 - 1)) atTop
      (𝓝 (-Complex.I*(delay s t:ℂ)*2)) := by
  have h := (phase_limit hs ht).mul ((wave_limit hs ht).add_const 1)
  rw [one_add_one_eq_two] at h
  exact h.congr (fun n => by ring)

#print axioms residual_bound
#print axioms wave_limit
#print axioms phase_limit
#print axioms square_limit
end ADM.Gowdy.Endpoints
