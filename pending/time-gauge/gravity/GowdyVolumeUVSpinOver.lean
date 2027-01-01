import GowdyVolumeUVSpinDiff
import GowdyVolumeUVSpinMetric
import GowdyVolumeUVSiteBound

/-! # Summable two-time overlap control for regular oscillator words

The occupied prefix is controlled by local Lipschitz estimates. Uniform
spinor estimates and the oscillator overlap formula give a summable
inverse-square frequency envelope after this prefix.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

private theorem unit_overlap {x y : Oscillator} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {C r : ℝ} (hC : 0 ≤ C) (hd : ‖y - x‖ ≤ C * |r|) :
    ‖⟪x,y⟫_ℂ - 1‖ ≤ (C + C^2) * |r| ∧
    1 - (⟪x,y⟫_ℂ).re ≤ (C + C^2) * |r|^2 := by
  constructor
  · have hxx : ⟪x,x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,hx]; norm_num
    rw [← hxx,← inner_sub_right]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hx,one_mul]
    exact hd.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg C))
      (abs_nonneg _))
  · have he := norm_sub_sq (𝕜 := ℂ) x y
    rw [hx,hy,norm_sub_rev] at he
    change ‖y-x‖^2 = 1^2 - 2 * (⟪x,y⟫_ℂ).re + 1^2 at he
    have hs := pow_le_pow_left₀ (norm_nonneg _) hd 2
    rw [mul_pow] at hs
    linarith only [he,hs,sq_nonneg ‖y-x‖,mul_nonneg hC (sq_nonneg |r|)]

private theorem norm_spin_inverse {u v x y : ℂ}
    (h : ‖u‖^2 - ‖v‖^2 = 1) (h' : ‖x‖^2 - ‖y‖^2 = 1) :
    ‖(conj u * x - conj v * y)⁻¹‖ ≤ 1 := by
  rw [← inner_squeezed h h']
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_squeezed h,norm_squeezed h',one_mul]

/-- A common summable majorant for overlap increments and their real losses
on the complete interval, including the finitely many occupied sites. -/
theorem spin_over {k : ℝ} (hk : k ≠ 0) (a L U : ℝ) (hl : L ≤ a) (hu : a ≤ U)
    (f : Product.Word ground) (hf : ∀ n, ∃ z, f.val n = ray z) :
    ∃ w : ℕ → ℝ, Summable w ∧ (∀ n, 0 ≤ w n) ∧
      ∀ b ∈ Icc L U, ∀ c ∈ Icc L U, ∀ n : ℕ,
        let z := ⟪smoothSite k a c n (f.val n),smoothSite k a b n (f.val n)⟫_ℂ
        ‖z-1‖ ≤ w n * |b-c| ∧ 1-z.re ≤ w n * |b-c|^2 := by
  choose label hlabel using hf
  choose D hD hLip using fun n => smoothSite_lip hk a L U n (label n)
  obtain ⟨C,hC,hh⟩ := spin_diff hk a L U hl hu
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hh.and (eventually_ge_atTop (Product.level f)))
  let w (n : ℕ) := if N ≤ n then 8*C^4/((n:ℝ)+1)^2 else D n + (D n)^2
  refine ⟨w,?_,?_,?_⟩
  · apply (summable_sq.mul_left (8*C^4)).congr_atTop
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [w,if_pos hn,mul_one_div]
  · intro n
    unfold w
    split
    · positivity
    · exact add_nonneg (hD n) (sq_nonneg _)
  intro b hb c hc n
  dsimp only
  by_cases hn : N ≤ n
  · obtain ⟨hd,hf'⟩ := hN n hn
    have hvac : f.val n = ray vacLabel := by
      rw [Product.after_level f n hf',ray_vacLabel]; rfl
    obtain ⟨hx,hy,hdx,hdy⟩ := hd c hc b hb
    rw [abs_sub_comm c b] at hdx hdy
    have h₁ := spin_det (omega k n) a c vacLabel
    have h₂ := spin_det (omega k n) a b vacLabel
    rw [hvac,smoothSite_ray hk,smoothSite_ray hk,inner_squeezed h₁ h₂]
    simp only [w,if_pos hn]
    exact spin_metric h₁ h₂ (norm_spin_inverse h₁ h₂) hC
      (le_add_of_nonneg_left (by positivity) : 1 ≤ (n:ℝ)+1) hx hy hdx hdy
  · rw [hlabel n]
    simp only [w,if_neg hn]
    exact unit_overlap (by rw [LinearIsometryEquiv.norm_map,ray_norm])
      (by rw [LinearIsometryEquiv.norm_map,ray_norm]) (hD n) (hLip n b hb c hc)

#print axioms spin_over

end ADM.Gowdy.VolumeUV
