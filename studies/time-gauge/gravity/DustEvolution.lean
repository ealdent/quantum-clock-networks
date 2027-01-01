import DustMultiply
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Norm-convergent time evolution in the energy representation

The exponential converges in operator norm. The same operator is
pointwise multiplication by the energy phase almost everywhere.
-/

noncomputable section
namespace DustEnergy.Band
open MeasureTheory Filter
open scoped InnerProductSpace

variable (B : Band)

def generator : B.Space →L[ℂ] B.Space := (-Complex.I) • B.energy

def evolve (t : ℝ) : B.Space →L[ℂ] B.Space := NormedSpace.exp ℝ (t • B.generator)

theorem series (t : ℝ) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (t • B.generator)^n) (B.evolve t) :=
  NormedSpace.exp_series_hasSum_exp' _

theorem evolve_zero : B.evolve 0 = 1 := by rw [evolve, zero_smul, NormedSpace.exp_zero]

theorem evolve_add (s t : ℝ) : B.evolve (s+t) = B.evolve s * B.evolve t := by
  unfold evolve
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl B.generator).smul_left s).smul_right t)

theorem evolve_adjoint (t : ℝ) : star (B.evolve t) = B.evolve (-t) := by
  rw [evolve, evolve, NormedSpace.star_exp, ← Complex.coe_smul t B.generator,
    ← Complex.coe_smul (-t) B.generator, star_smul, generator, star_smul,
    B.energy_selfAdjoint.star_eq]
  simp

theorem evolve_unitary (t : ℝ) : B.evolve t ∈ unitary (B.Space →L[ℂ] B.Space) := by
  rw [unitary.mem_iff, B.evolve_adjoint, ← B.evolve_add, ← B.evolve_add,
    neg_add_cancel, add_neg_cancel, B.evolve_zero]
  exact ⟨rfl,rfl⟩

theorem evolve_norm (t : ℝ) (f : B.Space) : ‖B.evolve t f‖ = ‖f‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (B.evolve_unitary t) f

theorem evolve_back (t : ℝ) (f : B.Space) : B.evolve t (B.evolve (-t) f) = f := by
  rw [← ContinuousLinearMap.mul_apply, ← B.evolve_add, add_neg_cancel, B.evolve_zero,
    ContinuousLinearMap.one_apply]

/-- The derivative exists in the operator norm. -/
theorem evolve_deriv (t : ℝ) : HasDerivAt B.evolve (B.generator * B.evolve t) t :=
  hasDerivAt_exp_smul_const' _ _

theorem evolve_continuous : Continuous B.evolve :=
  continuous_iff_continuousAt.mpr fun t => (B.evolve_deriv t).continuousAt

theorem schrodinger (t : ℝ) (f : B.Space) :
    HasDerivAt (fun s : ℝ => B.evolve s f) ((-Complex.I) • B.energy (B.evolve t f)) t := by
  let applyF := (ContinuousLinearMap.apply ℂ B.Space f).restrictScalars ℝ
  exact applyF.hasFDerivAt.comp_hasDerivAt t (B.evolve_deriv t)

theorem strongly_continuous (f : B.Space) : Continuous fun t : ℝ => B.evolve t f :=
  continuous_iff_continuousAt.mpr fun t => (B.schrodinger t f).continuousAt

def phase (t : ℝ) : C(B.Point, ℂ) :=
  NormedSpace.exp ℂ ((-Complex.I * (t : ℂ)) • B.coordinate)

theorem phase_apply (t : ℝ) (x : B.Point) :
    B.phase t x = Complex.exp (-Complex.I * ((t * (x : ℝ) : ℝ) : ℂ)) := by
  let e := ContinuousMap.evalAlgHom ℂ ℂ x
  have h : Continuous e := continuous_eval_const x
  have eq := NormedSpace.map_exp ℂ e h ((-Complex.I * (t : ℂ)) • B.coordinate)
  change B.phase t x = NormedSpace.exp ℂ ((-Complex.I * (t : ℂ)) * ((x : ℝ) : ℂ)) at eq
  rw [eq, Complex.exp_eq_exp_ℂ, Complex.ofReal_mul, mul_assoc]

theorem evolve_eq_multiply (t : ℝ) : B.evolve t = B.multiply (B.phase t) := by
  rw [phase, NormedSpace.map_exp ℂ B.multiply B.multiply_continuous, map_smul,
    evolve, NormedSpace.exp_eq_exp ℝ ℂ, generator, energy, ← Complex.coe_smul,
    smul_smul, mul_comm (t : ℂ)]

theorem evolve_ae (t : ℝ) (f : B.Space) :
    ⇑(B.evolve t f) =ᵐ[B.μ] fun x => Complex.exp (-Complex.I * ((t * (x : ℝ) : ℝ) : ℂ)) * f x := by
  rw [B.evolve_eq_multiply]
  simpa only [B.phase_apply] using B.multiply_ae (B.phase t) f

#print axioms series
#print axioms evolve_zero
#print axioms evolve_add
#print axioms evolve_adjoint
#print axioms evolve_unitary
#print axioms evolve_norm
#print axioms evolve_back
#print axioms evolve_deriv
#print axioms evolve_continuous
#print axioms schrodinger
#print axioms strongly_continuous
#print axioms phase_apply
#print axioms evolve_eq_multiply
#print axioms evolve_ae
end DustEnergy.Band
