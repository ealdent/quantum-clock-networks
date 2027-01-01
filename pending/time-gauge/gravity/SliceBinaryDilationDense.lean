import SliceBinaryDilationBand

/-! # Density of the union of finite Fourier bands strictly above zero -/
noncomputable section
namespace ADM.Slice.BinaryCell
open Set MeasureTheory Filter Pair Shift Hardy
open Gowdy.Weyl (fourier)
open GroupLaw (energy)
open scoped Topology InnerProductSpace InnerProduct ContDiff
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1350000

variable {T a b R B : ℝ}

private def radius (n : ℕ) : ℝ := n + 2

private theorem radius_large (n : ℕ) : 1 < radius n := by unfold radius; linarith

private def excluded (n : ℕ) : Set ℝ := (Icc (radius n)⁻¹ (radius n))ᶜ

private theorem excluded_meas (n : ℕ) : MeasurableSet (excluded n) :=
  measurableSet_Icc.compl

private theorem excluded_anti : Antitone excluded := by
  intro m n h
  have he : radius m ≤ radius n := add_le_add_right (Nat.cast_le.mpr h) _
  have hi := one_div_le_one_div_of_le (zero_lt_one.trans (radius_large m)) he
  rw [one_div,one_div] at hi
  exact compl_subset_compl.mpr (Icc_subset_Icc hi he)

private theorem excluded_nonpos {r : ℝ} (hr : r ∈ ⋂ n : ℕ, excluded n) : r ≤ 0 := by
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt (max r r⁻¹)
  have h₁ : r ≤ radius n := by
    unfold radius
    linarith only [(max_lt_iff.mp hn).1]
  have h₂ : r⁻¹ ≤ radius n := by
    unfold radius
    linarith only [(max_lt_iff.mp hn).2]
  have he := one_div_le_one_div_of_le (inv_pos.mpr h) h₂
  rw [one_div,one_div,inv_inv] at he
  exact (mem_iInter.mp hr n) ⟨he,h₁⟩

private def tail (n : ℕ) (g : H) : H :=
  ((Lp.memLp g).indicator (excluded_meas n)).toLp _

private theorem tail_ae (n : ℕ) (g : H) :
    ⇑(tail n g) =ᵐ[volume] (excluded n).indicator (⇑g) := MemLp.coeFn_toLp _

private theorem tail_norm (n : ℕ) (g : H) :
    ‖tail n g‖^2 = (∫ r in excluded n, ⟪g r,g r⟫_ℂ).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),L2.inner_def,← integral_indicator (excluded_meas n)]
  apply congrArg Complex.re
  apply integral_congr_ae
  filter_upwards [tail_ae n g] with r hr
  by_cases hm : r ∈ excluded n
  · rw [hr,indicator_of_mem hm,indicator_of_mem hm]
  rw [hr,indicator_of_notMem hm,indicator_of_notMem hm,inner_zero_left]

private theorem tail_limit (x : Space) :
    Tendsto (fun n => ‖tail n (fourier (embed x))‖) atTop (𝓝 0) := by
  let g := fourier (embed x)
  have hi : (∫ r in ⋂ n : ℕ, excluded n, ⟪g r,g r⟫_ℂ) = 0 := by
    rw [← integral_indicator (MeasurableSet.iInter excluded_meas)]
    apply integral_eq_zero_of_ae
    have hn : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := by rw [ae_iff]; simp
    have hx : ∀ᵐ r : ℝ ∂volume, r < 0 → g r = 0 := (mem_iff (embed x)).mp x.property
    filter_upwards [hn,hx] with r hr he
    change ((⋂ n : ℕ, excluded n).indicator (fun r => ⟪g r,g r⟫_ℂ)) r = (0:ℂ)
    by_cases hm : r ∈ ⋂ n : ℕ, excluded n
    · rw [indicator_of_mem hm,he ((excluded_nonpos hm).lt_of_ne hr),inner_zero_left]
    rw [indicator_of_notMem hm]
  have ht := tendsto_setIntegral_of_antitone excluded_meas excluded_anti
    ⟨0,(L2.integrable_inner (𝕜 := ℂ) g g).integrableOn⟩
  rw [hi] at ht
  have hh : Tendsto (fun n => ‖tail n g‖^2) atTop (𝓝 0) := by
    simp_rw [tail_norm]
    exact Complex.continuous_re.continuousAt.tendsto.comp ht
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hh.sqrt

/-- Every positive-frequency vector is a norm limit of vectors with
compact frequency support bounded away from zero. -/
theorem band_dense (x : Space) :
    ∃ y : ℕ → Space, Tendsto y atTop (𝓝 x) ∧ ∀ n, ∃ a b : ℝ,
      0 < a ∧ a < b ∧ Supported (Icc a b) (fourier (embed (y n))) := by
  let g := fourier (embed x)
  let v (n : ℕ) := g - tail n g
  have hv (n : ℕ) : Supported (Icc (radius n)⁻¹ (radius n)) (v n) := by
    filter_upwards [Lp.coeFn_sub g (tail n g),tail_ae n g] with r hr ht hm
    rw [show v n = g - tail n g from rfl,hr,Pi.sub_apply,ht,
      indicator_of_mem (show r ∈ excluded n from hm),sub_self]
  have hp (n : ℕ) : 0 < (radius n)⁻¹ := inv_pos.mpr (zero_lt_one.trans (radius_large n))
  have hm (n : ℕ) : fourier.symm (v n) ∈ positive := by
    rw [mem_iff,fourier.apply_symm_apply]
    filter_upwards [hv n] with r hr hn
    exact hr (fun h => (hn.trans (hp n)).not_ge h.1)
  let y (n : ℕ) : Space := ⟨fourier.symm (v n),hm n⟩
  have hy (n : ℕ) : fourier (embed (y n)) = v n := fourier.apply_symm_apply _
  refine ⟨y,?_,fun n => ⟨_,_,hp n,(inv_lt_one_of_one_lt₀ (radius_large n)).trans
    (radius_large n),by rw [hy]; exact hv n⟩⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he (n : ℕ) : ‖y n - x‖ = ‖tail n g‖ := by
    rw [← embed.norm_map,← fourier.norm_map,map_sub,map_sub,hy]
    change ‖g - tail n g - g‖ = _
    rw [sub_right_comm,sub_self,zero_sub,norm_neg]
  simp_rw [he]
  exact tail_limit x

#print axioms tail_limit
#print axioms band_dense
end ADM.Slice.BinaryCell
