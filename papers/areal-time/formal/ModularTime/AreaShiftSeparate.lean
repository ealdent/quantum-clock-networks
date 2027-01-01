import ModularTime.AreaShiftShare

/-! All distinct fixed fractional speed allocations below one can be
separated by a common total budget after the field limit. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Shift
open Real Set
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Filter
open scoped Topology

variable {x y c : ℝ} {D : ℕ → ℝ → ℝ} {δ : ℕ → ℝ}

theorem Spectral.deviation (h : Spectral D δ) (hx : x ∈ Ico (0:ℝ) 1) (c : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)^2*(price (D n) n (speed x n)+speed x n-budget c n))
      atTop (𝓝 (π*(c-correction x))) := by
  have ht := (h.negligible hx.1).add (budget_difference (correction x) c)
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (x/(1-x)))]
    with n hn hl
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [← leading_share hx hp hl]
  ring

theorem Spectral.separate (h : Spectral D δ) (hx : x ∈ Ico (0:ℝ) 1)
    (hy : y ∈ Ico (0:ℝ) 1) (hc : correction x < c) (hc' : c < correction y) :
    ∀ᶠ n : ℕ in atTop, price (D n) n (speed y n) < budget c n-speed y n ∧
      budget c n-speed x n < price (D n) n (speed x n) := by
  filter_upwards [(h.deviation hx c).eventually
    (lt_mem_nhds (mul_pos pi_pos (sub_pos.mpr hc))),
    (h.deviation hy c).eventually (gt_mem_nhds
      (mul_neg_of_pos_of_neg pi_pos (sub_neg.mpr hc')))] with n ha hb
  have ha' := pos_of_mul_pos_right ha (sq_nonneg (n:ℝ))
  have hb' := neg_of_mul_neg_right hb (sq_nonneg (n:ℝ))
  constructor <;> linarith only [ha',hb']

theorem Spectral.any_pair (h : Spectral D δ) (hx : x ∈ Ico (0:ℝ) 1)
    (hy : y ∈ Ico (0:ℝ) 1) (hxy : x < y) :
    ∃ c ∈ Ioo (correction x) (correction y), ∀ᶠ n : ℕ in atTop,
      price (D n) n (speed y n) < budget c n-speed y n ∧
      budget c n-speed x n < price (D n) n (speed x n) := by
  obtain ⟨c,h1,h2⟩ := exists_between (correction_strict (Ico_subset_Icc_self hx)
    (Ico_subset_Icc_self hy) hxy)
  exact ⟨c,⟨h1,h2⟩,h.separate hx hy h1 h2⟩

end ModularTime.Gowdy.HistoryReader.Shift
