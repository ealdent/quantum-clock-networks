import ConeEnergyDensity

/-! # Local inequalities and boundary loss on a shrinking interval -/
noncomputable section
namespace ADM.Cone.Energy
open MeasureTheory Set Filter KG
open scoped Interval Topology RealInnerProductSpace
set_option maxHeartbeats 840000

variable {m b V t δ : ℝ} {A : ℝ → ℝ} {L : Scalar} {w F : Field}

private theorem young (hδ : 0 < δ) (a f : ℂ) :
    2 * ⟪a, f⟫ ≤ δ * ‖a‖^2 + δ⁻¹ * ‖f‖^2 := by
  refine le_trans (mul_le_mul_of_nonneg_left (real_inner_le_norm a f) (by norm_num : (0:ℝ) ≤ 2)) ?_
  apply le_of_mul_le_mul_left _ hδ
  field_simp
  nlinarith [sq_nonneg (δ * ‖a‖ - ‖f‖)]

private theorem flux_abs {q : ℝ} (hq : 0 < q) (hb : 0 ≤ b) (hs : q ≤ b^2)
    (a d : ℂ) : |2*q*⟪a,d⟫| ≤ b * (‖a‖^2 + q * ‖d‖^2) := by
  let r := Real.sqrt q
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have he : r^2 = q := Real.sq_sqrt hq.le
  have ht : r ≤ b := Real.sqrt_le_iff.mpr ⟨hb, hs⟩
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2*q)]
  calc
    _ ≤ 2*q*(‖a‖*‖d‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
    _ ≤ r * (‖a‖^2 + q*‖d‖^2) := by
      rw [← he]
      nlinarith only [mul_nonneg hr (sq_nonneg (‖a‖-r*‖d‖))]
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (by positivity)

theorem at_time {h : Scalar} (hc : Continuous h) (t : ℝ) :
    Continuous (fun x => h (t,x)) := hc.comp (continuous_const.prodMk continuous_id)

theorem square_cont (hf : Continuous F) : Continuous (square F) := hf.norm.pow 2

theorem square_nonneg (F : Field) (x₀ R t : ℝ) (hR : 0 ≤ R) :
    0 ≤ slab (square F) x₀ R t :=
  intervalIntegral.integral_nonneg (by linarith : x₀ - R ≤ x₀ + R) (fun _ _ => sq_nonneg _)

namespace Control
variable (h : Control m b V A L w F)
include h

theorem mass_density (ht : t ∈ Icc 1 V) (x : ℝ) :
    m^2 * square w (t,x) ≤ density A L w (t,x) := by
  have hq := h.posA t ht
  rw [density, square]
  exact le_add_of_nonneg_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (h.boundL t ht x) (sq_nonneg _))

theorem temporal_density (ht : t ∈ Icc 1 V) (x : ℝ) :
    ‖dt w (t,x)‖^2 ≤ density A L w (t,x) := by
  have hq := h.posA t ht
  have hl := (sq_nonneg _).trans (h.boundL t ht x)
  rw [density]
  dsimp only
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

theorem flux_bound (ht : t ∈ Icc 1 V) (x : ℝ) :
    |flux A w (t,x)| ≤ b * density A L w (t,x) := by
  have hl := (sq_nonneg _).trans (h.boundL t ht x)
  exact (flux_abs (h.posA t ht) h.speed (h.boundA t ht) _ _).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg hl (sq_nonneg ‖w (t,x)‖))) h.speed)

theorem slope_bound (ht : t ∈ Icc 1 V) (hδ : 0 < δ) (x : ℝ) :
    slope A L w (t,x) ≤ divergence A w (t,x) +
      δ * density A L w (t,x) + δ⁻¹ * square F (t,x) := by
  rw [h.balance ht x, square]
  linarith only [young hδ (dt w (t,x)) (F (t,x)),
    mul_le_mul_of_nonneg_left (h.temporal_density ht x) hδ.le,
    mul_nonpos_of_nonpos_of_nonneg (h.decA t ht) (sq_nonneg ‖dx w (t,x)‖),
    mul_nonpos_of_nonpos_of_nonneg (h.decL t ht x) (sq_nonneg ‖w (t,x)‖)]

theorem mass_slab (ht : t ∈ Icc 1 V) (x₀ R : ℝ) (hR : 0 ≤ R) :
    m^2 * slab (square w) x₀ R t ≤ slab (density A L w) x₀ R t := by
  rw [slab, slab, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on (by linarith)
    ((continuous_const.mul (at_time (square_cont h.smoothW.continuous) t)).intervalIntegrable _ _)
    ((at_time h.density_cont t).intervalIntegrable _ _) (fun x _ => h.mass_density ht x)

theorem slope_slab (ht : t ∈ Icc 1 V) (hδ : 0 < δ) (x₀ R : ℝ) (hR : 0 ≤ R) :
    slab (slope A L w) x₀ R t ≤ flux A w (t,x₀+R) - flux A w (t,x₀-R) +
      δ * slab (density A L w) x₀ R t + δ⁻¹ * slab (square F) x₀ R t := by
  have hd := (at_time h.divergence_cont t).intervalIntegrable (μ := volume) (x₀-R) (x₀+R)
  have he := ((at_time h.density_cont t).intervalIntegrable (μ := volume) (x₀-R) (x₀+R)).const_mul δ
  have hf := ((at_time (square_cont h.contF) t).intervalIntegrable (μ := volume) (x₀-R) (x₀+R)).const_mul δ⁻¹
  have hdiv := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h.flux_deriv t x) hd
  unfold slab
  rw [← hdiv, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hd he, ← intervalIntegral.integral_add (hd.add he) hf]
  exact intervalIntegral.integral_mono_on (by linarith)
    ((at_time h.slope_cont t).intervalIntegrable _ _) ((hd.add he).add hf)
    (fun x _ => h.slope_bound ht hδ x)

end Control
#print axioms Control.mass_density
#print axioms Control.flux_bound
#print axioms Control.slope_bound
#print axioms Control.mass_slab
#print axioms Control.slope_slab
end ADM.Cone.Energy
