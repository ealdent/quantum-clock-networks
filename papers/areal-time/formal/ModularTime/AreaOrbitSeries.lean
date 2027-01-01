import ModularTime.AreaOrbitAverage

/-! Distinct pairs (k,j) may have the same product. Orthogonality is
used only at fixed Fourier order k, then a weighted bound across orders. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Real Finset MeasureTheory
set_option maxHeartbeats 1350000
variable {s r : Finset ℕ}

theorem multi_order {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hs : ∀ j ∈ s, 0 < j) (hr : ∀ k ∈ r, 0 < k)
    (θ : ℕ → ℕ → ℝ) (v : ℕ → ℕ → H) {c : ℕ → ℝ}
    (hc : ∀ j ∈ s, ∑ k ∈ r, (k:ℝ)^2*‖v k j‖^2 ≤ c j) :
    (∫ t in (0:ℝ)..π, ‖∑ k ∈ r, signal s k (θ k) (v k) t‖^2) ≤
      π^2/6 * (π/2 * ∑ j ∈ s, c j) := by
  let f := fun k => signal s k (θ k) (v k)
  have hf (k : ℕ) : Continuous (f k) :=
    continuous_finset_sum s fun j _ => (wave_cont _ _).smul continuous_const
  have hi (k : ℕ) : Continuous (fun t => (k:ℝ)^2 * ‖f k t‖^2) :=
    continuous_const.mul ((hf k).norm.pow _)
  have ha : Continuous (fun t => π^2/6 * ∑ k ∈ r, (k:ℝ)^2 * ‖f k t‖^2) :=
    continuous_const.mul (continuous_finset_sum _ fun k _ => hi k)
  have hb : Continuous (fun t => ‖∑ k ∈ r, f k t‖^2) :=
    (continuous_finset_sum _ fun k _ => hf k).norm.pow _
  refine (intervalIntegral.integral_mono_on pi_pos.le (hb.intervalIntegrable _ _)
    (ha.intervalIntegrable _ _) (fun t _ => weighted_square hr (fun k => f k t))).trans ?_
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finset_sum
    (f:=fun (k : ℕ) t => (k:ℝ)^2 * ‖f k t‖^2) fun k _ => (hi k).intervalIntegrable _ _]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ = π/2 * ∑ k ∈ r, ∑ j ∈ s, (k:ℝ)^2 * ‖v k j‖^2 := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      unfold f
      rw [intervalIntegral.integral_const_mul,mean_square hs (hr _ hk),← mul_sum,mul_left_comm]
    _ ≤ _ := by
      rw [sum_comm]
      exact mul_le_mul_of_nonneg_left (sum_le_sum hc) (by positivity)

theorem small_amplitude {a b e : ℝ} (he : 0 ≤ e) (h : a^2 ≤ (1+e)^2-1)
    (hba : b ≤ a^2) (hb1 : b ≤ |a|) : b ≤ 3*e := by
  rcases le_total e 1 with h1|h1
  · nlinarith only [hba,h,he,h1]
  apply hb1.trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  nlinarith only [h,h1]

theorem capped_sum {x e : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hs : ∀ j ∈ s, 0 < j) (he : ∀ j ∈ s, 0 ≤ e j)
    (hb : ∑ j ∈ s, e j ≤ R^2)
    (h1 : ∀ j ∈ s, x j ≤ 1) (hx : ∀ j ∈ s, x j * j ≤ e j) :
    ∑ j ∈ s, x j ≤ 2*R := by
  let u := s.filter (fun j : ℕ => (j:ℝ) ≤ R)
  have hu : u ⊆ Icc 1 ⌊R⌋₊ := by
    intro j hj
    obtain ⟨h,hl⟩ := mem_filter.mp hj
    exact mem_Icc.mpr ⟨hs j h,Nat.le_floor hl⟩
  have hcard : (u.card:ℝ) ≤ R := calc
    _ ≤ (⌊R⌋₊:ℝ) := by
      exact_mod_cast (show u.card ≤ ⌊R⌋₊ from (card_le_card hu).trans (by simp))
    _ ≤ _ := Nat.floor_le hR.le
  have ht : (∑ j ∈ s, x j)*R ≤ ∑ j ∈ s, ((if (j:ℝ) ≤ R then R else 0)+e j) := by
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    split_ifs with h
    · exact (mul_le_of_le_one_left hR.le (h1 j hj)).trans (le_add_of_nonneg_right (he j hj))
    · rw [zero_add]
      rcases le_total (x j) 0 with hh|hh
      · exact (mul_nonpos_of_nonpos_of_nonneg hh hR.le).trans (he j hj)
      · exact (mul_le_mul_of_nonneg_left (le_of_not_ge h) hh).trans (hx j hj)
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at ht
  change (∑ j ∈ s, x j)*R ≤ (u.card:ℝ)*R + ∑ j ∈ s, e j at ht
  exact le_of_mul_le_mul_right (by nlinarith only [ht,hb,mul_le_mul_of_nonneg_right hcard hR.le]) hR

end ModularTime.Gowdy.Typical
