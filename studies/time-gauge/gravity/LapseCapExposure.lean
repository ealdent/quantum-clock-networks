import LapseCapDensity

/-! # The contact vanishes exactly on zero-volume support -/
noncomputable section
namespace ADM.LapseShell.Cap
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory TorusSpace Torus Budget Quantum
open scoped Real
set_option maxRecDepth 3400
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {out : R → R → Torus.State μ F} {κ : ℝ}

variable (d : Density Ω) (x : Torus.State μ F)

theorem density_meas (p : R) : Measurable fun z => smear (charge d z) p := by
  have h : Measurable (fun y : Ω × Cell => sample p y.2 * c (d.v y.1 y.2)) :=
    ((sample_cont p).measurable.comp measurable_snd).mul
      (d.measurable.mul ((measurable_const.add d.measurable).inv.pow_const 4))
  exact (StronglyMeasurable.integral_prod_right (ν:=ν)
    (f:=fun z y => sample p y * c (d.v z y)) h.stronglyMeasurable).measurable

theorem density_int (p : R) : Integrable (fun z => smear (charge d z) p * ρ x z) μ := by
  refine ((rho_int x).const_mul (Real.sqrt (avg (p*p)))).mono'
    (((density_meas d p).aestronglyMeasurable).mul (rho_int x).aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  have hρ : 0 ≤ ρ x z := sq_nonneg _
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hρ]
  exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (by
    rw [sq_abs]
    exact smear_cs _ _)) hρ

def exposure : R →+ ℝ where
  toFun p := ∫ z, smear (charge d z) p * ρ x z ∂μ
  map_zero' := by simp
  map_add' p q := by
    simp only [map_add,add_mul]
    exact integral_add (density_int d x p) (density_int d x q)

/-- All volume collapses on the part of the ensemble seen by the state. -/
def Collapsed : Prop := ∀ᵐ z ∂μ, x z ≠ 0 → ∀ᵐ y ∂ν, d.v z y = 0

theorem exposure_zero : exposure d x 1 = 0 ↔ Collapsed d x := by
  have hn : ∀ᵐ z ∂μ, 0 ≤ smear (charge d z) 1 * ρ x z :=
    Eventually.of_forall fun _ => mul_nonneg (smear_nonneg _) (sq_nonneg _)
  change (∫ z, smear (charge d z) 1 * ρ x z ∂μ) = 0 ↔ _
  rw [integral_eq_zero_iff_of_nonneg_ae hn (density_int d x 1)]
  refine eventually_congr (Eventually.of_forall fun z => ?_)
  change smear (charge d z) 1 * ρ x z = 0 ↔ _
  rw [mul_eq_zero,charge_zero,ρ,sq_eq_zero_iff,norm_eq_zero]
  tauto

theorem visible (hv : ∀ᵐ z ∂μ, ¬ ∀ᵐ y ∂ν, d.v z y = 0) (hx : x ≠ 0) :
    ¬ Collapsed d x := by
  intro h
  have hρ : ρ x =ᵐ[μ] 0 := by
    filter_upwards [h,hv] with z hz hzy
    have : x z = 0 := by_contra fun he => hzy (hz he)
    simp [ρ,this]
  have he := integral_eq_zero_of_ae hρ
  rw [rho_norm,sq_eq_zero_iff,norm_eq_zero] at he
  exact hx he
#print axioms density_meas
#print axioms density_int
#print axioms exposure_zero
#print axioms visible

end ADM.LapseShell.Cap
