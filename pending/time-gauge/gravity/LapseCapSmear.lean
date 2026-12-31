import LapseCapCell

/-! # Bounded field insertions and their square estimate -/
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

/-- A spatial multiplier. No differentiability in the space variable is needed. -/
structure UnitField where
  f : Cell → ℝ
  meas : Measurable f
  pos : ∀ᵐ x ∂ν, 0 ≤ f x
  one : ∀ᵐ x ∂ν, f x ≤ 1

theorem UnitField.integrable (a : UnitField) (p : R) :
    Integrable (fun x => sample p x * a.f x) ν := by
  refine (sample_int p).mono ((sample_cont p).measurable.mul a.meas).aestronglyMeasurable ?_
  filter_upwards [a.pos,a.one] with x h k
  rw [norm_mul,Real.norm_eq_abs (a.f x),abs_of_nonneg h]
  exact mul_le_of_le_one_right (norm_nonneg _) k

def smear (a : UnitField) : R →ₗ[ℝ] ℝ where
  toFun p := ∫ x, sample p x * a.f x ∂ν
  map_add' p q := by
    simp only [sample,map_add,add_mul]
    exact integral_add (a.integrable p) (a.integrable q)
  map_smul' r p := by
    simp only [sample,map_smul,smul_eq_mul,RingHom.id_apply,mul_assoc,integral_const_mul]

theorem smear_one (a : UnitField) : smear a 1 = ∫ x, a.f x ∂ν := by
  simp [smear, sample]

theorem unit_integrable (a : UnitField) : Integrable a.f ν := by
  simpa only [sample,map_one,one_mul] using a.integrable 1

theorem smear_nonneg (a : UnitField) : 0 ≤ smear a 1 := by
  rw [smear_one]
  exact integral_nonneg_of_ae a.pos

theorem smear_zero (a : UnitField) : smear a 1 = 0 ↔ ∀ᵐ x ∂ν, a.f x = 0 := by
  rw [smear_one]
  exact integral_eq_zero_iff_of_nonneg_ae a.pos (unit_integrable a)

theorem smear_cs (a : UnitField) (p : R) : (smear a p)^2 ≤ avg (p*p) := by
  let m := smear a p
  have h := integral_mono_ae ((a.integrable p).const_mul (2*m))
    ((sample_int (p*p)).add (integrable_const (m^2))) (by
      filter_upwards [a.pos,a.one] with x hx hy
      change 2*m*(sample p x * a.f x) ≤ sample (p*p) x + m^2
      have e : sample (p*p) x = sample p x * sample p x := map_mul (eval (loc x)) p p
      rw [e]
      have hv : 0 ≤ 1 - (a.f x)^2 := by nlinarith
      nlinarith only [sq_nonneg (sample p x - m * a.f x),mul_nonneg (sq_nonneg m) hv])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add (sample_int (p*p)) (integrable_const _),
    sample_avg,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at h
  change 2*m*m ≤ avg (p*p) + m^2 at h
  change m^2 ≤ _
  linarith
#print axioms UnitField.integrable
#print axioms smear_one
#print axioms unit_integrable
#print axioms smear_nonneg
#print axioms smear_zero
#print axioms smear_cs

end ADM.LapseShell.Cap
