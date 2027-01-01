import GowdyVolumeUVSmoothBound
import GowdyVolumeUVShearTower
import GowdyVolumeUVPhaseProd

/-! # Vacuum bounds with explicit scale momentum

At a single harmonic the small-rotation estimate controls the complex
overlap error. Large rotations obey the same quadratic bound by unitarity.
The summable harmonic weights then give a global estimate for every signed
nonzero momentum.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

private theorem site_contraction (k A b : ℝ) (n : ℕ) :
    ‖⟪ket 0,smoothSite k A b n (ket 0)⟫_ℂ‖ ≤ 1 := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map,ket_norm,one_mul]

/-- Single-harmonic estimate, uniform in all signed nonzero momenta. -/
theorem smooth_site_global (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k b : ℝ}, k ≠ 0 → |b-A| ≤ 1 → ∀ n : ℕ,
      ‖⟪ket 0,smoothSite k A b n (ket 0)⟫_ℂ - 1‖ ≤
        1/((n:ℝ)+1)^2 * (C * |k|^2 * |b-A|^2) := by
  let D := Real.exp (1-A) / (8*Real.pi) / 4
  have hD : 0 < D := by unfold D; positivity
  refine ⟨8*D^2,by positivity,?_⟩
  intro k b hk hb n
  let d := D * |k| / ((n:ℝ)+1)
  have hd : 0 ≤ d := by unfold d; positivity
  have hg (t) (ht : t ∈ uIcc A b) : |shearRate (omega k n) t| / 4 ≤ d := by
    have ht' := (abs_sub_left_of_mem_uIcc ht).trans hb
    have he : -t ≤ 1 - A := by linarith only [(abs_le.mp ht').1]
    rw [shearRate_omega,abs_mul,abs_of_pos (by positivity :
      0 < Real.exp (-t) / (8*Real.pi*((n:ℝ)+1)))]
    calc
      _ ≤ |k| * (Real.exp (1-A) / (8*Real.pi*((n:ℝ)+1))) / 4 := by gcongr
      _ = d := by unfold d D; rw [← div_div]; ring
  refine le_trans (b := 8 * (d * |b-A|)^2) ?_ (le_of_eq ?_)
  · by_cases hs : d * |b-A| ≤ 1/2
    · have he := (spin_evolves (omega_ne hk n) A vacLabel.val).short_bound
        (fun t => spin_det (omega k n) A t vacLabel)
        (a := A) (by rw [spin_self]; rfl) hd hs hg
      rw [smoothSite_overlap hk]
      exact he.2.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
    · have hs' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (not_le.mp hs).le 2
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      linarith only [hs',site_contraction k A b n]
  · unfold d
    rw [mul_pow,div_pow,mul_pow]
    ring

#print axioms smooth_site_global

/-- The complex vacuum overlap departs from unity by at most second order
in both the momentum and the elapsed time. -/
theorem smooth_vac_overlap (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k b : ℝ}, k ≠ 0 → |b-A| ≤ 1 →
      ‖⟪Ω,smoothTower k A b Ω⟫_ℂ - 1‖ ≤ C * |k|^2 * |b-A|^2 := by
  obtain ⟨D,hD,he⟩ := smooth_site_global A
  let w (n : ℕ) := 1/((n:ℝ)+1)^2
  have hw (n) : 0 ≤ w n := by unfold w; positivity
  refine ⟨(∑' n, w n)*D,mul_nonneg (tsum_nonneg hw) hD,?_⟩
  intro k b hk hb
  have ht := (tendsto_const_nhds (x := Ω)).inner (𝕜 := ℂ) (smoothTower_tendsto k A b Ω)
  refine le_of_tendsto ((ht.sub_const 1).norm) (Eventually.of_forall fun N => ?_)
  change ‖⟪Product.ket (Product.reference ground),
    Product.cutoff ground (smoothSite k A b) N (Product.ket (Product.reference ground))⟫_ℂ - 1‖ ≤ _
  rw [cutoff_vacuum]
  let r := D * |k|^2 * |b-A|^2
  have hr : 0 ≤ r := by unfold r; positivity
  have hp := VolumeUVProduct.prod_deviation (Finset.range N)
    (fun n => ⟪ket 0,smoothSite k A b n (ket 0)⟫_ℂ) w r
    (fun n _ => site_contraction k A b n)
    (fun n _ => by rw [abs_of_nonneg hr]; exact he hk hb n)
  rw [abs_of_nonneg hr] at hp
  refine hp.trans ?_
  have hs : ∑ i ∈ Finset.range N, w i ≤ ∑' i, w i :=
    summable_sq.sum_le_tsum _ (fun i _ => hw i)
  refine (mul_le_mul_of_nonneg_right hs hr).trans_eq ?_
  unfold r
  ring

#print axioms smooth_vac_overlap

/-- Uniform domination of time difference quotients by a multiple of the
absolute scale momentum, without a momentum cutoff. -/
theorem smooth_vac_lip (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k b : ℝ}, k ≠ 0 → |b-A| ≤ 1 →
      ‖smoothTower k A b Ω - Ω‖ ≤ C * |k| * |b-A| := by
  obtain ⟨D,hD,he⟩ := smooth_vac_overlap A
  refine ⟨Real.sqrt (2*D),Real.sqrt_nonneg _,?_⟩
  intro k b hk hb
  have hz := Complex.re_le_norm (1 - ⟪Ω,smoothTower k A b Ω⟫_ℂ)
  rw [Complex.sub_re,Complex.one_re,norm_sub_rev] at hz
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_rev,norm_sub_sq (𝕜 := ℂ),LinearIsometryEquiv.norm_map,vacuum_unit,
    mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  change (1:ℝ)^2 - 2 * (⟪Ω,smoothTower k A b Ω⟫_ℂ).re + 1^2 ≤ _
  linarith only [hz,he hk hb]

#print axioms smooth_vac_lip

end ADM.Gowdy.VolumeUV
