import TorusGravitonTime

/-! # A universal logarithmic level for the joint detector

The instrument can select its lattice level using only h. Every n is
attained on a specified half-open interval in h, including the upper end.
-/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


def level (h : ℝ) : ℕ := ⌊(Real.log (1/h) / 256) ^ ((1:ℝ) / 5)⌋₊

variable {h : ℝ}

theorem level_range (hh : 0 < h) (h1 : h ≤ 1) :
    256 * (level h:ℝ)^5 ≤ Real.log (1/h) ∧
      Real.log (1/h) < 256 * ((level h:ℝ) + 1)^5 := by
  have hl := Real.log_nonneg ((le_div_iff₀ hh).mpr (by simpa using h1) :
    1 ≤ 1 / h)
  let u := Real.log (1/h) / 256
  have hu : 0 ≤ u := by unfold u; positivity
  have hr := Real.rpow_nonneg hu ((1:ℝ) / 5)
  have he : (u ^ ((1:ℝ) / 5)) ^ (5:ℕ) = u := by
    simpa only [Nat.cast_ofNat,one_div] using
      Real.rpow_inv_natCast_pow hu (by decide : (5:ℕ) ≠ 0)
  have h₀ : (level h:ℝ)^5 ≤ u :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hr) 5).trans_eq he
  have h₂ : u < ((level h:ℝ) + 1)^5 := by
    exact he.symm.trans_lt (pow_lt_pow_left₀ (Nat.lt_floor_add_one _) hr (by decide : (5:ℕ) ≠ 0))
  unfold u at h₀ h₂
  constructor <;> linarith only [h₀,h₂]

theorem level_range_exp (hh : 0 < h) (h1 : h ≤ 1) :
    Real.exp (-(256 * ((level h:ℝ) + 1)^5)) < h ∧
      h ≤ Real.exp (-(256 * (level h:ℝ)^5)) := by
  obtain ⟨hl,hu⟩ := level_range hh h1
  rw [one_div,Real.log_inv] at hl hu
  exact ⟨(Real.lt_log_iff_exp_lt hh).mp (by linarith only [hu]),
    (Real.log_le_iff_le_exp hh).mp (by linarith only [hl])⟩

/-- Exact thresholds at positive h ≤ 1. -/
theorem le_level_iff (hh : 0 < h) (h1 : h ≤ 1) (n : ℕ) :
    n ≤ level h ↔ h ≤ Real.exp (-(256 * (n:ℝ)^5)) := by
  obtain ⟨hl,hu⟩ := level_range_exp hh h1
  constructor
  · intro hn
    exact hu.trans (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n)
        (by exact_mod_cast hn : (n:ℝ) ≤ (level h:ℝ)) 5) (by norm_num))))
  · intro he
    by_contra! hn
    have ht : (level h:ℝ) + 1 ≤ (n:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
    exact (not_le_of_gt hl) (he.trans (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 5) (by norm_num)))))

theorem level_eq_iff (hh : 0 < h) (h1 : h ≤ 1) (n : ℕ) :
    level h = n ↔ Real.exp (-(256 * ((n:ℝ)+1)^5)) < h ∧
      h ≤ Real.exp (-(256 * (n:ℝ)^5)) := by
  constructor
  · intro e
    simpa only [e] using level_range_exp hh h1
  · rintro ⟨hl,hu⟩
    apply Nat.le_antisymm _ ((le_level_iff hh h1 n).mpr hu)
    apply Nat.le_of_not_gt
    intro hlt
    have hg := (le_level_iff hh h1 (n+1)).mp hlt
    rw [Nat.cast_add,Nat.cast_one] at hg
    exact (not_le_of_gt hl) hg

theorem level_at (n : ℕ) : level (Real.exp (-(256 * (n:ℝ)^5))) = n := by
  have hs : Real.exp (-(256 * (n:ℝ)^5)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by simp)
  apply (level_eq_iff (Real.exp_pos _) hs n).mpr
  refine ⟨Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left ?_ (by norm_num))),le_rfl⟩
  exact pow_lt_pow_left₀ (by linarith) (Nat.cast_nonneg n) (by decide)

theorem level_limit : Tendsto level (𝓝[>] (0:ℝ)) atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds
      (Real.exp_pos (-(256 * (n:ℝ)^5))))] with h hh hs
  have h1 := hs.le.trans (Real.exp_le_one_iff.mpr (by simp))
  exact (le_level_iff hh h1 n).mpr hs.le

#print axioms level_range
#print axioms level_eq_iff
#print axioms level_at
#print axioms level_limit

end ADM.Quantum.Osgood.Pair
