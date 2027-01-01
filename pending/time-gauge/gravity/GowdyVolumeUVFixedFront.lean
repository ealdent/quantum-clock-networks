import GowdyVolumeUVTransverse

/-! # Approximation using integer repetitions of one fixed field shear

Floor rounding costs at most the absolute size of the slice increment.
The nonzero transverse derivative converts the rounded increments into
the common finite displacement of the two field coefficients.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Rigidity
open Filter
open Complex (I)
open scoped ComplexConjugate Topology
set_option maxHeartbeats 850000
set_option maxRecDepth 2800

theorem round_mul {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝[≠] 0)) (c : ℝ) :
    ∃ m : ℕ → ℤ, Tendsto (fun j => (m j : ℝ) * x j) atTop (𝓝 c) := by
  obtain ⟨ht, hn⟩ := tendsto_nhdsWithin_iff.mp hx
  refine ⟨fun j => ⌊c / x j⌋, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have ha : Tendsto (fun j => |x j|) atTop (𝓝 0) := by simpa using ht.abs
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ha
  filter_upwards [hn] with j hj
  have he : x j ≠ 0 := hj
  have hu : |(⌊c / x j⌋ : ℝ) - c / x j| ≤ 1 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith only [Int.lt_floor_add_one (c / x j)]
  rw [Real.dist_eq, show (⌊c / x j⌋ : ℝ) * x j - c =
      ((⌊c / x j⌋ : ℝ) - c / x j) * x j by rw [sub_mul, div_mul_cancel₀ _ he], abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hu

private theorem limit_eq {w g : ℝ} (hw : w ≠ 0) (hg : g ≠ 0) (a t : ℝ) :
    I * (((2 * (t-1) / (g * w * Real.exp a) : ℝ) : ℂ) * g) / 2 *
      -(I * w * (Real.exp a : ℂ)) = (t : ℂ) - 1 := by
  have hW := Complex.ofReal_ne_zero.mpr hw
  have hG := Complex.ofReal_ne_zero.mpr hg
  have hA := Complex.ofReal_ne_zero.mpr (Real.exp_pos a).ne'
  push_cast
  field_simp
  linear_combination (1 - (t : ℂ)) * Complex.I_sq

theorem fixed_front {w g : ℝ} (hw : w ≠ 0) (hg : g ≠ 0) (a t : ℝ)
    {B : ℕ → ℝ} (hB : Tendsto B atTop (𝓝[≠] a)) :
    ∃ m : ℕ → ℤ,
      Tendsto (fun j => front w a (B j) + I * (((m j : ℝ) * g : ℝ) : ℂ) / 2 *
        (back w a (B j) - front w a (B j))) atTop (𝓝 (t : ℂ)) ∧
      Tendsto (fun j => back w a (B j) + I * (((m j : ℝ) * g : ℝ) : ℂ) / 2 *
        (back w a (B j) - front w a (B j))) atTop (𝓝 (t : ℂ)) := by
  obtain ⟨ht, hn⟩ := tendsto_nhdsWithin_iff.mp hB
  have hx : Tendsto (fun j => B j - a) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.sub_const a, ?_⟩
    exact hn.mono fun _ hj => sub_ne_zero.mpr hj
  obtain ⟨m, hm⟩ := round_mul hx (2 * (t - 1) / (g * w * Real.exp a))
  have hf0 : front w a a = 1 := by simp [front,Pair.u_init,Pair.v_init]
  have hd0 : front w a a - back w a a = 0 := by simp [back,hf0,turn_self]
  have hf : Tendsto (fun j => front w a (B j)) atTop (𝓝 (1:ℂ)) := by
    rw [← hf0]
    exact ((((solve w a).du a).add ((solve w a).dv a)).continuousAt.tendsto.comp ht)
  have hd := transverse_deriv w a
  have hb : Tendsto (fun j => back w a (B j)) atTop (𝓝 (1:ℂ)) := by
    simpa only [Function.comp_def, hd0, sub_zero, sub_sub_cancel]
      using hf.sub (hd.continuousAt.tendsto.comp ht)
  have hs : Tendsto (fun j => ((B j - a : ℝ) : ℂ)⁻¹ * (back w a (B j) - front w a (B j)))
      atTop (𝓝 (-(I * w * (Real.exp a : ℂ)))) := by
    simpa only [Function.comp_def, slope_def_module, hd0, sub_zero, Complex.real_smul,
      Complex.ofReal_inv, ← mul_neg, neg_sub]
      using ((hasDerivAt_iff_tendsto_slope.mp hd).comp hB).neg
  have hq : Tendsto (fun j => I * (((m j : ℝ) * g : ℝ) : ℂ) / 2 *
      (back w a (B j) - front w a (B j))) atTop (𝓝 ((t : ℂ) - 1)) := by
    have hh := (((hm.ofReal.mul_const (g : ℂ)).const_mul I).div_const (2 : ℂ)).mul hs
    rw [limit_eq hw hg a t] at hh
    refine hh.congr' ?_
    filter_upwards [hn] with j hj
    have he : ((B j - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hj)
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    field_simp
  refine ⟨m, ?_, ?_⟩
  · simpa only [add_sub_cancel] using hf.add hq
  · simpa only [add_sub_cancel] using hb.add hq

#print axioms round_mul
#print axioms fixed_front

end ADM.Gowdy.VolumeUV.Rigidity
