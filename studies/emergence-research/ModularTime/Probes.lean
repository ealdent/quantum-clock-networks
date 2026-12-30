import ModularTime.Spectroscopy
import Mathlib.LinearAlgebra.Projection
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Linear functionals of a table. The penalty is nonnegative on
each phase atom, and its zeros are exactly the required subspace. -/
namespace ModularTime.Comparison
open Real Set Finset MeasureTheory Returns Unwrap Dates Submodule
open scoped ComplexConjugate
noncomputable section
variable {d : ℕ} {J : Type*}
abbrev Cloud (J : Type*) := J → J → ℂ
abbrev Port (J : Type*) := (J → ℝ) × ℝ

def vector (z : Port J) (i : J) := turn (z.2*z.1 i)
def sample (z : Port J) : Cloud J := beat z.1 z.2
variable [Fintype J]

def dot (a : J → ℂ) : (J → ℂ) →L[ℂ] ℂ :=
  ∑ i, a i • (ContinuousLinearMap.proj i)

theorem dot_apply (a v : J → ℂ) : dot a v = ∑ i, a i * v i := by simp [dot]

def column (a : J → ℂ) : Cloud J →L[ℂ] (J → ℂ) :=
  ContinuousLinearMap.pi fun i => (dot (fun j => conj (a j))).comp (ContinuousLinearMap.proj i)

theorem column_sample (a : J → ℂ) (z : Port J) :
    column a (sample z) = conj (dot a (vector z)) • vector z := by
  ext i
  simp only [column,ContinuousLinearMap.pi_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,dot_apply,map_sum,Pi.smul_apply,smul_eq_mul,sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [sample,beat,vector,map_mul]
  ring

def strength (a : J → ℂ) : Cloud J →L[ℝ] ℝ :=
  Complex.reCLM.comp (((dot a).comp (column a)).restrictScalars ℝ)

theorem strength_sample (a : J → ℂ) (z : Port J) :
    strength a (sample z) = ‖dot a (vector z)‖^2 := by
  change (dot a (column a (sample z))).re = _
  rw [column_sample,map_smul,smul_eq_mul,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  exact Complex.ofReal_re _

abbrev Projection (J : Type*) [Fintype J] := (J → ℂ) →L[ℂ] (J → ℂ)

def weightsOf (B : Projection J) (j i : J) := B (Pi.basisFun ℂ J i) j

theorem basis_row (B : Projection J) (j : J) (v : J → ℂ) :
    dot (weightsOf B j) v = B v j := by
  let φ : Module.Dual ℂ (J → ℂ) := (LinearMap.proj j).comp B.toLinearMap
  exact (dot_apply _ _).trans (expand φ v).symm

def penalty (B : Projection J) := ∑ j, strength (weightsOf B j)

theorem penalty_sample (B : Projection J) (z : Port J) :
    penalty B (sample z) = ∑ j, ‖B (vector z) j‖^2 := by
  simp [penalty,strength_sample,basis_row]

theorem cost (B : Projection J) (z : Port J) :
    ‖B (vector z)‖^2 ≤ penalty B (sample z) := by
  rw [penalty_sample]
  refine (sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mpr ?_ |>.trans (sq_sqrt ?_).le
  · refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr fun i => ?_
    exact le_sqrt_of_sq_le (single_le_sum (f := fun j => ‖B (vector z) j‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ i))
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem hidden (B : Projection J) (z : Port J) :
    penalty B (sample z) = 0 ↔ B (vector z) = 0 := by
  constructor
  · intro e
    have h := cost B z
    rw [e] at h
    exact norm_eq_zero.mp (by nlinarith)
  intro e
  simp [penalty_sample,e]

theorem remove (W : Submodule ℂ (J → ℂ)) :
    ∃ B : Projection J, ∀ v, B v = 0 ↔ v ∈ W := by
  obtain ⟨L,h⟩ := Submodule.exists_isCompl W
  refine ⟨h.symm.projection.toContinuousLinearMap,fun v => ?_⟩
  change v ∈ LinearMap.ker h.symm.projection ↔ v ∈ W
  rw [h.symm.projection_ker]

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {T : J → ℝ}

theorem sample_ok (μ : Measure ℝ) [IsFiniteMeasure μ] (T : J → ℝ) :
    Integrable (fun x => sample (T,x)) μ := by
  rw [integrable_pi_iff]
  intro i
  rw [integrable_pi_iff]
  exact beat_ok μ T i

theorem mean_sample (μ : Measure ℝ) [IsFiniteMeasure μ] (T : J → ℝ) :
    (∫ x, sample (T,x) ∂μ) = kernel μ T := by
  ext i j
  have h := integrable_pi_iff.mp (sample_ok μ T)
  rw [eval_integral h i]
  exact eval_integral (integrable_pi_iff.mp (h i)) j

end
end ModularTime.Comparison
