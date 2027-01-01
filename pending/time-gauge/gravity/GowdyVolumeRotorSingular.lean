import GowdyVolumeRotorSoft

/-! # Detecting the reciprocal domain by transverse fluctuations

A bounded sequence of transverse norms would bound the longitudinal
coefficient on the fixed first filtered pair. Fatou's inequality
then gives a square-integrable reciprocal. Therefore a packet outside
the domain has filtered pairs of arbitrarily large transverse norm.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History MeasureTheory Filter ArealFourier VolumeProp
open scoped InnerProductSpace Topology ENNReal
set_option maxHeartbeats 1100000
set_option maxRecDepth 2900

variable {f : Weyl.H} {F g : ℕ → Weyl.H}

theorem soft_fatou (h : ∀ n, SoftPair f n (F n) (g n)) {D : ℝ} (hb : ∀ n, ‖g n‖ ≤ D) :
    ∃ y, Reciprocal f y := by
  let r (k : ℝ) := ((|k|⁻¹ : ℝ) : ℂ) * f k
  have hk : ∀ᵐ k : ℝ ∂volume, k ≠ 0 := by rw [ae_iff]; simp
  have hg : ∀ᵐ k : ℝ ∂volume, Tendsto (fun n => g n k) atTop (𝓝 (r k)) := by
    filter_upwards [hk,ae_all_iff.mpr h] with k hn he
    have ht := (Complex.continuous_ofReal.continuousAt.tendsto.comp (soft_limit hn)).mul
      (tendsto_const_nhds (x := f k))
    exact ht.congr' (Eventually.of_forall fun n => (he n).2.symm)
  have hl : eLpNorm r 2 volume ≤ ENNReal.ofReal D := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (Lp.memLp (g n)).1) r hg).trans ?_
    refine liminf_le_of_le (h := ?_)
    intro b he
    obtain ⟨n,hn⟩ := he.exists
    refine hn.trans ?_
    rw [← Lp.enorm_def,← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hr : MemLp (fun k : ℝ => (k:ℂ)⁻¹ * f k) 2 volume := by
    refine ⟨Complex.continuous_ofReal.measurable.inv.aestronglyMeasurable.mul
        (Lp.memLp f).1,lt_of_le_of_lt (le_trans ?_ hl) ENNReal.ofReal_lt_top⟩
    refine eLpNorm_mono fun k => ?_
    simp [r,Complex.norm_real,Real.norm_eq_abs]
  refine ⟨hr.toLp _,?_⟩
  filter_upwards [hk,hr.coeFn_toLp] with k hn he
  rw [he,smul_eq_mul,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hn)]

theorem soft_coercive (hf : f ≠ 0) (h : ∀ n, SoftPair f n (F n) (g n))
    {D : ℝ} (hb : ∀ n, ‖reject (F n) (g n)‖ ≤ D) :
    ∃ y, Reciprocal f y := by
  refine soft_fatou h (D := D + ((‖g 0‖ + D) / ‖F 0‖) * ‖f‖) ?_
  intro n
  let z := part (F n) (g n)
  have h₁ : ‖g n - z • F n‖ ≤ D := hb n
  have h₂ : ‖g 0 - z • F 0‖ ≤ D := ((h n).anchor (h 0) z).trans h₁
  have hz : ‖z‖ ≤ (‖g 0‖ + D) / ‖F 0‖ := by
    apply (le_div_iff₀ (norm_pos_iff.mpr ((h 0).ne_zero hf))).mpr
    rw [← norm_smul]
    have ht := norm_sub_le (g 0) (g 0 - z • F 0)
    rw [sub_sub_cancel] at ht
    exact ht.trans (add_le_add le_rfl h₂)
  have ht := norm_add_le (g n - z • F n) (z • F n)
  rw [sub_add_cancel,norm_smul] at ht
  exact ht.trans (add_le_add h₁
    (mul_le_mul hz (h n).norm_bound (norm_nonneg _) ((norm_nonneg _).trans hz)))

theorem unbounded_transverse (hf : f ≠ 0) (hs : ¬ ∃ y, Reciprocal f y) (D : ℝ) :
    ∃ (n : ℕ) (F g : Weyl.H), SoftPair f n F g ∧ D < ‖reject F g‖ := by
  choose F g h using soft_pair f
  by_contra! hb
  exact hs (soft_coercive hf h (fun n => hb n _ _ (h n)))

#print axioms soft_fatou
#print axioms soft_coercive
#print axioms unbounded_transverse
end ADM.Gowdy.VolumeRotor
