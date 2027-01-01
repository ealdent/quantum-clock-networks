import DustTowerEnergy
import DustReadings

/-!
# The unitary group and exact ray separation on all towers

The exponential converges in operator norm. At every index it acts
by the one-band evolution. A single nonzero component suffices to
separate any two times, even if the family is infinite.
-/
noncomputable section
namespace DustEnergy.Towers
open MeasureTheory Filter
open scoped InnerProductSpace Topology
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {W : Type} [AddCommGroup W] [Module ℂ W] {H : Module.End ℂ W}
variable (T : Towers H) (B : Band)

def generator := (-Complex.I) • T.energy B

def evolve (t : ℝ) : T.Space B →L[ℂ] T.Space B := T.diagonal B (B.evolve t)

theorem component_evolve (t : ℝ) (f : T.Space B) (i : T.Index) :
    T.component B i (T.evolve B t f) = B.evolve t (T.component B i f) :=
  T.component_diagonal B _ _ _

private theorem map_time {A C : Type} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAlgebra ℂ A] [IsScalarTower ℝ ℂ A] [NormedRing C] [NormedAlgebra ℝ C]
    [NormedAlgebra ℂ C] [IsScalarTower ℝ ℂ C] [CompleteSpace A]
    (j : A →ₐ[ℂ] C) (cj : Continuous j) (t : ℝ) (x : A) :
    j (NormedSpace.exp ℝ (t • ((-Complex.I) • x))) =
      NormedSpace.exp ℝ (t • ((-Complex.I) • j x)) := by
  rw [NormedSpace.map_exp ℝ j cj, ← smul_assoc t (-Complex.I) x, map_smul, smul_assoc]

theorem evolve_exp (t : ℝ) : T.evolve B t = NormedSpace.exp ℝ (t • T.generator B) := by
  exact map_time (T.diagonal B) (T.diagonal_continuous B) t B.energy

theorem series (t : ℝ) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (t • T.generator B)^n) (T.evolve B t) := by
  rw [T.evolve_exp]
  exact NormedSpace.exp_series_hasSum_exp' _

theorem evolve_zero : T.evolve B 0 = 1 := by rw [evolve, B.evolve_zero, map_one]

theorem evolve_add (s t : ℝ) : T.evolve B (s+t) = T.evolve B s * T.evolve B t := by
  rw [evolve, B.evolve_add, map_mul]
  rfl

theorem evolve_adjoint (t : ℝ) : star (T.evolve B t) = T.evolve B (-t) := by
  rw [evolve, T.diagonal_star, B.evolve_adjoint]
  rfl

theorem evolve_unitary (t : ℝ) :
    T.evolve B t ∈ unitary (T.Space B →L[ℂ] T.Space B) := by
  apply unitary.mem_iff.mpr
  constructor
  · rw [T.evolve_adjoint, ← T.evolve_add, neg_add_cancel]
    exact T.evolve_zero B
  · rw [T.evolve_adjoint, ← T.evolve_add, add_neg_cancel]
    exact T.evolve_zero B

theorem evolve_norm (t : ℝ) (f : T.Space B) : ‖T.evolve B t f‖ = ‖f‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (T.evolve_unitary B t) f

theorem evolve_deriv (t : ℝ) :
    HasDerivAt (T.evolve B) (T.generator B * T.evolve B t) t := by
  rw [show T.evolve B = (fun s => NormedSpace.exp ℝ (s • T.generator B)) from
    funext (T.evolve_exp B)]
  exact hasDerivAt_exp_smul_const' _ _

theorem evolve_continuous : Continuous (T.evolve B) :=
  continuous_iff_continuousAt.mpr fun t => (T.evolve_deriv B t).continuousAt

theorem schrodinger (t : ℝ) (f : T.Space B) :
    HasDerivAt (fun s : ℝ => T.evolve B s f)
      ((-Complex.I) • T.energy B (T.evolve B t f)) t := by
  let applyF := (ContinuousLinearMap.apply ℂ (T.Space B) f).restrictScalars ℝ
  exact applyF.hasFDerivAt.comp_hasDerivAt t (T.evolve_deriv B t)

theorem strongly_continuous (f : T.Space B) : Continuous fun t : ℝ => T.evolve B t f :=
  continuous_iff_continuousAt.mpr fun t => (T.schrodinger B t f).continuousAt

theorem separate {f : T.Space B} (hf : f ≠ 0) {s t : ℝ} (hst : s ≠ t) :
    ¬ ∃ z : ℂ, T.evolve B s f = z • T.evolve B t f := by
  obtain ⟨i,hi⟩ := T.component_ne_zero B f hf
  rintro ⟨z,hz⟩
  apply B.separate hi hst
  refine ⟨z, ?_⟩
  rw [← T.component_evolve, ← T.component_evolve, hz, map_smul]

#print axioms component_evolve
#print axioms evolve_exp
#print axioms series
#print axioms evolve_zero
#print axioms evolve_add
#print axioms evolve_adjoint
#print axioms evolve_unitary
#print axioms evolve_norm
#print axioms evolve_deriv
#print axioms evolve_continuous
#print axioms schrodinger
#print axioms strongly_continuous
#print axioms separate
end DustEnergy.Towers
