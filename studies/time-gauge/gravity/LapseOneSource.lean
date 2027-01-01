import LapseOneExposed
import LapseOneRough

/-! # The oriented trace contact and the bounded metric reading -/
noncomputable section
namespace ADM.LapseShell.One
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory Torus TorusSpace Quantum
open scoped Real
set_option maxRecDepth 3600
open Cap (Density smear cap charge sample ν Cell)
open LocalHessian (Lattice)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {s : Study R (Torus.State μ F)} {d : Density Ω} {l p e : R} {κ r : ℝ} {k : Lattice}
def field (d : Density Ω) (z : Ω) := smear (cap d z)

/-- κ is the nonzero kinetic coefficient, before the fixed 3/4 trace
factor. ρ is taken with the actual state, without normalization. -/
def contact (d : Density Ω) (x : Torus.State μ F) (l : R) (κ : ℝ) (p : R) (z : Ω) :=
  ((3/4)*κ) * (smear (charge d z) (l*p*p) * ρ x z)

def orient (κ r : ℝ) := r / ((3/4)*κ)

theorem field_meas (d : Density Ω) (p : R) : Measurable fun z => field d z p := by
  have h : Measurable (fun y : Ω × Cell => sample p y.2 * Cap.a (d.v y.1 y.2)) :=
    ((Cap.sample_cont p).measurable.comp measurable_snd).mul
      (measurable_const.add d.measurable).inv
  exact (StronglyMeasurable.integral_prod_right (ν:=ν)
    (f:=fun z y => sample p y * Cap.a (d.v z y)) h.stronglyMeasurable).measurable

theorem field_variable (d : Density Ω) (hp : ∀ x, |eval x p| ≤ 1) :
    Variable (fun z => field d z p) := by
  refine ⟨field_meas d _,fun z => ?_⟩
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs]
  exact (Cap.smear_cs _ _).trans (test_volume_sq zero_le_one hp)

theorem contact_int (d : Density Ω) (x : Torus.State μ F) (l : R) (κ : ℝ) (p : R) :
    Integrable (contact d x l κ p) μ :=
  (Cap.density_int d x _).const_mul _

omit [InnerProductSpace ℂ F] in
theorem oriented (d : Density Ω) (x : Torus.State μ F) (l : R) (hκ : κ ≠ 0)
    (p : R) (z : Ω) (r : ℝ) :
    orient κ r * contact d x l κ p z = r * smear (charge d z) (l*p*p) * ρ x z := by
  rw [orient,contact,← mul_assoc,div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hκ),mul_assoc r]
#print axioms field_meas
#print axioms field_variable
#print axioms contact_int
#print axioms oriented

end ADM.LapseShell.One
