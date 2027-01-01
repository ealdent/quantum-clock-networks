import ShearWeakHilbert
import ShearCovariantMeasurement
import Mathlib.Algebra.QuadraticDiscriminant

/-! # Event forms of a common POVM and real polarization -/
noncomputable section
namespace ADM.Quantum.Shear.Weak
open MeasureTheory Filter
open scoped Topology InnerProductSpace
attribute [local instance] VolumeLaw.cylinders
set_option maxHeartbeats 1180000
set_option synthInstance.maxHeartbeats 250000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (M : POVM H) (x y : H)

/-- Unnormalized Born measure. Only laws at unit vectors matter. -/
def born : Measure Q :=
  ENNReal.ofReal (‖x‖^2) • M.law (((‖x‖:ℂ)⁻¹) • x)

theorem born_unit (hx : ‖x‖ = 1) : born M x = M.law x := by
  simp only [born,hx,one_pow,Complex.ofReal_one,inv_one,one_smul,ENNReal.ofReal_one]

private theorem unit_of_ne_zero {x : H} (hx : x ≠ 0) :
    ‖((‖x‖:ℂ)⁻¹) • x‖ = 1 := by
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem born_mass : born M x Set.univ = ENNReal.ofReal (‖x‖^2) := by
  by_cases hx : x = 0
  · simp [born,hx]
  haveI := M.probability _ (unit_of_ne_zero hx)
  rw [born,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]

instance : IsFiniteMeasure (born M x) :=
  ⟨by rw [born_mass]; exact ENNReal.ofReal_lt_top⟩

theorem born_form {S : Set Q} {F : Form H}
    (hf : ∀ v, ‖v‖ = 1 → (F v v).re = (M.law v S).toReal) :
    (born M x).real S = (F x x).re := by
  by_cases hx : x = 0
  · simp [hx,born,measureReal_def]
  have e := form_scale F (‖x‖:ℂ) (((‖x‖:ℂ)⁻¹) • x)
  rw [hf _ (unit_of_ne_zero hx),
    smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)),
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at e
  rw [e,measureReal_def,born,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _)]

def edge (S : Set Q) : ℝ :=
  (born M (x+y)).real S - (born M x).real S - (born M y).real S

private theorem expand_form (F : Form H) (r s : ℝ) :
    (F ((r:ℂ) • x + (s:ℂ) • y) ((r:ℂ) • x + (s:ℂ) • y)).re =
      r^2 * (F x x).re + r*s*((F (x+y) (x+y)).re - (F x x).re - (F y y).re)
        + s^2 * (F y y).re := by
  simp only [map_add,LinearMap.add_apply,LinearMap.smul_apply,map_smulₛₗ F,map_smul,
    smul_eq_mul,Complex.add_re,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  ring

theorem born_expand {S : Set Q} (hS : MeasurableSet S) (r s : ℝ) :
    (born M ((r:ℂ) • x + (s:ℂ) • y)).real S =
      r^2 * (born M x).real S + r*s*edge M x y S + s^2 * (born M y).real S := by
  obtain ⟨F,hF⟩ := M.event S hS
  simp only [edge,born_form M _ hF]
  exact expand_form _ _ F r s

def mean (f : Q → ℝ) : ℝ := ∫ z, f z ∂born M x

def variation (f : Q → ℝ) : ℝ := mean M (x+y) f - mean M x f - mean M y f

theorem mean_sum (f : SimpleFunc Q ℝ) :
    mean M x f = ∑ t ∈ f.range, (born M x).real (f ⁻¹' {t}) * t := by
  rw [mean,f.integral_eq_sum (f.integrable_of_isFiniteMeasure)]
  simp only [smul_eq_mul]

theorem variation_sum (f : SimpleFunc Q ℝ) :
    variation M x y f = ∑ t ∈ f.range, edge M x y (f ⁻¹' {t}) * t := by
  simp only [variation,mean_sum,edge,sub_mul,Finset.sum_sub_distrib]

theorem square_sum (f : SimpleFunc Q ℝ) :
    mean M x (fun z => (f z)^2) = ∑ t ∈ f.range, (born M x).real (f ⁻¹' {t}) * t^2 := by
  let g : ℝ → ℝ := fun t => t^2
  change (∫ z, (f.map g) z ∂born M x) = _
  rw [← SimpleFunc.integral_eq_integral _ (SimpleFunc.integrable_of_isFiniteMeasure _),
    SimpleFunc.map_integral f g (f.integrable_of_isFiniteMeasure) (show (0:ℝ)^2 = 0 by norm_num)]
  rfl

theorem mass_sum (f : SimpleFunc Q ℝ) :
    ‖x‖^2 = ∑ t ∈ f.range, (born M x).real (f ⁻¹' {t}) := by
  simp only [measureReal_def]
  rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),f.sum_range_measure_preimage_singleton,
    born_mass,ENNReal.toReal_ofReal (sq_nonneg _)]

theorem simple_expand (f : SimpleFunc Q ℝ) (s : ℝ) :
    mean M (x + (s:ℂ) • y) f =
      mean M x f + s*variation M x y f + s^2*mean M y f := by
  have h (t : ℝ) := born_expand M x y (f.measurableSet_fiber t) 1 s
  simp only [Complex.ofReal_one,one_smul,one_pow,one_mul] at h
  simp only [mean_sum,variation_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [h t]
  ring

theorem simple_bound (f : SimpleFunc Q ℝ) :
    (variation M x y f)^2 ≤ 4 * ‖y‖^2 * mean M x (fun z => (f z)^2) := by
  apply sub_nonpos.mp
  apply discrim_le_zero
  intro s
  rw [mass_sum M y f,variation_sum,square_sum,Finset.sum_mul,Finset.sum_mul,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro t _
  have he := born_expand M x y (f.measurableSet_fiber t) t s
  have hn : 0 ≤ (born M ((t:ℂ) • x + (s:ℂ) • y)).real (f ⁻¹' {t}) :=
    ENNReal.toReal_nonneg
  rw [he] at hn
  exact hn.trans_eq (by ring)

#print axioms born_expand
#print axioms simple_expand
#print axioms simple_bound
end ADM.Quantum.Shear.Weak
