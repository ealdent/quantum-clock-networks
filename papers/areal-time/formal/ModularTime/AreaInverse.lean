import ModularTime.AreaMeter
import ModularTime.AreaDesign

noncomputable section
namespace ModularTime.Gowdy.Pair
open Real Finset Set MeasureTheory
variable {ι : Type*} [Fintype ι] {h w : ι → ℝ} {L x y : ℝ}

theorem continuous_meter (h L : ℝ) : ContinuousOn (meter h) (Icc (0:ℝ) L) := by
  let f (x z : ℝ) := freq h x*(1-z)/max (freq h x*(1-z)+freq (h/2) x*z) 1
  have hcont : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f freq
    apply Continuous.div (by fun_prop) (by fun_prop)
    exact fun _ => (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne'
  have hc : Continuous (fun x => ∫ z in (0:ℝ)..1, f x z) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hcont continuous_const
  refine hc.continuousOn.congr (fun x hx => ?_)
  unfold meter avg
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro z hz
  have he : 1 ≤ freq h x*(1-z)+freq (h/2) x*z := by
    have hu := mul_le_mul_of_nonneg_right (one h hx.1) (sub_nonneg.mpr hz.2)
    have hv := mul_le_mul_of_nonneg_right (one (h/2) hx.1) hz.1
    linarith
  simp only [f,mix,odds,mul_one,max_eq_left he]

def panel (h w : ι → ℝ) (x : ℝ) := ∑ i, w i * meter (h i) x
def strength (h w : ι → ℝ) := ∑ i, w i * h i^2

theorem panel_slope (hh : ∀ i, h i ∈ Icc (0:ℝ) 1) (hw : ∀ i, 0 ≤ w i)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ L) :
    strength h w * (y-x) ≤ (64 * (freq 1 L)^4) * (panel h w y - panel h w x) := by
  have hL := pos 1 ((hx.trans hxy).trans hy)
  unfold strength panel
  rw [sum_mul,← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  have h1 := (div_le_iff₀ (by positivity : 0 < 64*(freq 1 L)^4)).mp
    (meter_lower hx hxy hy (hh i))
  linarith only [mul_le_mul_of_nonneg_left h1 (hw i)]

/-- Invert the exact weighted response and clip to the model interval.
This is a single estimator for every admissible input and every reading. -/
theorem decode (hL : 0 ≤ L) (hh : ∀ i, h i ∈ Icc (0:ℝ) 1) (hw : ∀ i, 0 ≤ w i) :
    ∃ est : ℝ → ℝ, ∀ y : ℝ, est y ∈ Icc 0 L ∧ ∀ x ∈ Icc 0 L,
      strength h w * |est y-x| ≤ (64 * (freq 1 L)^4) * |y - panel h w x| := by
  let F := panel h w
  let C := 64*(freq 1 L)^4
  have hC : 0 < C := by have := pos 1 hL; unfold C; positivity
  have hS : 0 ≤ strength h w := sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have hc : ContinuousOn F (Icc 0 L) :=
    continuousOn_finset_sum _ (fun i _ => continuousOn_const.mul (continuous_meter (h i) L))
  have hm : MonotoneOn F (Icc 0 L) := by
    intro x hx z hz hxz
    apply sub_nonneg.mp
    exact nonneg_of_mul_nonneg_right ((mul_nonneg hS (sub_nonneg.mpr hxz)).trans
      (panel_slope hh hw hx.1 hxz hz.2)) hC
  have hFL := hm (left_mem_Icc.mpr hL) (right_mem_Icc.mpr hL) hL
  let g (y : ℝ) := min (max y (F 0)) (F L)
  have ht (y : ℝ) : ∃ z ∈ Icc 0 L, F z = g y :=
    intermediate_value_Icc hL hc ⟨le_min (le_max_right _ _) hFL,min_le_right _ _⟩
  choose est hest he using ht
  refine ⟨est,fun y => ⟨hest y,fun x hx => ?_⟩⟩
  have h1 := hm (left_mem_Icc.mpr hL) hx hx.1
  have h2 := hm hx (right_mem_Icc.mpr hL) hx.2
  have hclip : |F (est y)-F x| ≤ |y-F x| := by
    rw [he]
    unfold g
    apply abs_le.mpr
    constructor
    · rw [le_sub_iff_add_le]
      exact le_min (le_trans (by linarith [neg_abs_le (y-F x)]) (le_max_left _ _))
        (by linarith [abs_nonneg (y-F x)])
    · rw [sub_le_iff_le_add]
      exact le_trans (min_le_left _ _) (max_le (by linarith [le_abs_self (y-F x)])
        (by linarith [abs_nonneg (y-F x)]))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hclip hC.le)
  rcases le_total x (est y) with hle|hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle),abs_of_nonneg (sub_nonneg.mpr (hm hx (hest y) hle))]
    exact panel_slope hh hw hx.1 hle (hest y).2
  · rw [abs_sub_comm,abs_sub_comm (F _),abs_of_nonneg (sub_nonneg.mpr hle),
      abs_of_nonneg (sub_nonneg.mpr (hm (hest y) hx hle))]
    exact panel_slope hh hw (hest y).1 hle hx.2

end ModularTime.Gowdy.Pair
