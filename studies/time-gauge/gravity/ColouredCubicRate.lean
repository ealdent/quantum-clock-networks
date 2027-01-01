import ColouredCubicFree

/-! # Linear growth of squared norm with the frequency cutoff -/
noncomputable section
namespace ADM.Quantum.HalfFock.ColouredCubic
open DensityCov.Momentum (Label cosine sine)
open TorusSpace Filter Axis WhiteCubic
open scoped Topology InnerProductSpace ComplexConjugate
open Classical
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1200000


private theorem free_model_bound (n : ℕ) :
    ∑ p ∈ band n, model 1 1 0 p ≤ (6 * constant (1/2)^2)*2^n := by
  have h (j : ℕ) : ∑ p ∈ band n with shell p = j, model 1 1 0 p ≤
      (3 * constant (1/2)^2)*2^j := by
    let w := tailWeight ((2:ℝ)^(-(2*(1:ℝ)))) (2*0)
    have u := shell_estimate (r:=((2:ℝ)^(-(1:ℝ)))) (by norm_num)
      (w:=w) (fun i => by unfold w tailWeight; positivity) (band n) j
    have e : (64*((2:ℝ)^(-(1:ℝ)))^3)^j * w j = 2^j := by
      unfold w tailWeight
      rw [←mul_assoc,←mul_pow]
      norm_num
    rw [e] at u
    change ∑ p ∈ band n with shell p = j, raw ((2:ℝ)^(-(1:ℝ))) p * w (shell p) ≤ _
    simpa only [Real.rpow_neg_one,one_div] using u
  have hm : ∀ p ∈ band n, shell p ∈ Finset.range (n+1) := fun p hp =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((mem_band p n).mp hp))
  rw [←Finset.sum_fiberwise_of_maps_to hm]
  refine (Finset.sum_le_sum (fun j _ => h j)).trans ?_
  rw [←Finset.mul_sum,geom_sum_eq (by norm_num : (2:ℝ) ≠ 1),pow_succ (2:ℝ) n]
  norm_num [constant]
  linarith

theorem free_amplitude_bounds {m : ℝ} (hm : 0 < m) :
    ∃ d D : ℝ, 0 < d ∧ 0 < D ∧ ∀ n : ℕ,
      d * 2^n ≤ ∑ p ∈ band n, amplitude m 1 1 0 p ^ 2 ∧
      ∑ p ∈ band n, amplitude m 1 1 0 p ^ 2 ≤ D * 2^n := by
  obtain ⟨d,hd,h⟩ := free_block hm
  obtain ⟨_,_,b,_,hb,e⟩ := square_compare hm 1 1 0
  have hc : 0 < constant (1/2)^2 := by norm_num [constant]
  refine ⟨d,b*(6*constant (1/2)^2),hd,by positivity,fun n => ⟨?_,?_⟩⟩
  · have u : patch n ⊆ band n := fun p hp => (mem_band p n).mpr (shell_patch hp).le
    exact (h n).trans (Finset.sum_le_sum_of_subset_of_nonneg u (fun _ _ _ => sq_nonneg _))
  · exact (Finset.sum_le_sum (s:=band n) (fun p _ => (e p).2)).trans (by
      rw [←Finset.mul_sum,mul_assoc b]
      exact mul_le_mul_of_nonneg_left (free_model_bound n) hb.le)

/-- The cube at level n contains exactly all three-momentum configurations
whose components in each leg are strictly below 2^(n+1) in absolute value. -/
theorem free_rate {m : ℝ} (hm : 0 < m) {c : ℂ} (hc : c ≠ 0) :
    ∃ d D : ℝ, 0 < d ∧ 0 < D ∧ ∀ n : ℕ,
      d * 2^n ≤ ‖partialWave (profile m 1 1 0 c) n‖^2 ∧
      ‖partialWave (profile m 1 1 0 c) n‖^2 ≤ D * 2^n := by
  obtain ⟨d,D,hd,hD,h⟩ := free_amplitude_bounds hm
  have e := norm_pos_iff.mpr hc
  refine ⟨6*(‖c‖^2*d),6*(‖c‖^2*D),by positivity,by positivity,fun n => ?_⟩
  simp only [partial_norm (profile_bose _ _ _ _ _),profile_norm,←Finset.mul_sum,mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h n).1 (sq_nonneg _)) (by norm_num),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h n).2 (sq_nonneg _)) (by norm_num)⟩

theorem free_cutoff_diverges {m : ℝ} (hm : 0 < m) {c : ℂ} (hc : c ≠ 0)
    {ψ : ℕ → Space} (he : ∀ n, ∀ p ∈ band n, ⟪ket p,ψ n⟫_ℂ = 6 * profile m 1 1 0 c p) :
    Tendsto (fun n => ‖ψ n‖^2) atTop atTop := by
  obtain ⟨d,_,hd,_,h⟩ := free_rate hm hc
  exact tendsto_atTop_mono
    (fun n => (h n).1.trans (finite_floor (profile_bose _ _ _ _ _) (he n)))
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop hd)

#print axioms free_amplitude_bounds
#print axioms free_rate
#print axioms free_cutoff_diverges
end ADM.Quantum.HalfFock.ColouredCubic
