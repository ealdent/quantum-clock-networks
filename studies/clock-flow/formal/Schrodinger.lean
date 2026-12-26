import ClockFlow.Display
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Define the comparison evolution by the ordinary spectral exponential,
not by iterating a clock rule. The sign of the parameter is conventional. -/
noncomputable section
namespace ClockFlow.Fine
open Complex Finset
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] {T : G →ₗ[ℂ] G} {z : ℝ}

def phase (z a : ℝ) : ℂ := 2*I*z*a

def evolve (t : T.IsSymmetric) (z : ℝ) (u : G) :=
  (t.eigenvectorBasis rfl).repr.symm <| WithLp.toLp 2
    fun i => exp (phase z (t.eigenvalues rfl i)) * (t.eigenvectorBasis rfl).repr u i

theorem coordinate (t : T.IsSymmetric) (z : ℝ) (u : G) (i : Fin (Module.finrank ℂ G)) :
    (t.eigenvectorBasis rfl).repr (evolve t z u) i =
      exp (phase z (t.eigenvalues rfl i)) * (t.eigenvectorBasis rfl).repr u i := by
  rw [evolve,LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem group (t : T.IsSymmetric) (z w : ℝ) (u : G) :
    evolve t z (evolve t w u) = evolve t (z+w) u := by
  apply (t.eigenvectorBasis rfl).repr.injective
  apply PiLp.ext
  intro i
  rw [coordinate,coordinate,coordinate,← mul_assoc,← exp_add]
  simp only [phase,ofReal_add,add_mul,mul_add]

theorem zero_time (t : T.IsSymmetric) (u : G) : evolve t 0 u = u := by
  apply (t.eigenvectorBasis rfl).repr.injective
  apply PiLp.ext
  intro i
  simp [coordinate,phase]

theorem conserve (t : T.IsSymmetric) (z : ℝ) (u : G) : ‖evolve t z u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (t.eigenvectorBasis rfl).repr.norm_map (evolve _ _ _),
    ← (t.eigenvectorBasis rfl).repr.norm_map u,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  exact sum_congr rfl fun i _ => by simp [coordinate,phase,norm_exp]

theorem eigen_bound (t : T.IsSymmetric) (c : small T) (i : Fin (Module.finrank ℂ G)) :
    |t.eigenvalues rfl i| ≤ 1 := by
  have a := c ((t.eigenvectorBasis rfl) i)
  rw [t.apply_eigenvectorBasis,norm_smul,OrthonormalBasis.norm_eq_one,mul_one] at a
  simpa using a

theorem scalar_tangent {a : ℝ} (p : 0 ≤ z) (fin : 2*z ≤ 1) (b : |a| ≤ 1) (v : ℂ) :
    ‖(exp (phase z a)-1-phase z a)*v‖ ≤ (2*z)^2 * ‖v‖ := by
  have k : ‖phase z a‖ ≤ 2*z := by
    simp only [phase,norm_mul,Complex.norm_ofNat,norm_I,mul_one,norm_real,
      Real.norm_eq_abs,abs_of_nonneg p]
    exact mul_le_of_le_one_right (by positivity) b
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (norm_exp_sub_one_sub_id_le (k.trans fin)).trans (pow_le_pow_left₀ (norm_nonneg _) k 2)

theorem tangent (t : T.IsSymmetric) (c : small T) (p : 0 ≤ z) (fin : 2*z ≤ 1) (u : G) :
    ‖evolve t z u - u - (2*I*z) • T u‖ ≤ (2*z)^2 * ‖u‖ := by
  have eq (i : Fin (Module.finrank ℂ G)) :
      (t.eigenvectorBasis rfl).repr (evolve t z u - u - (2*I*z) • T u) i =
        (exp (phase z (t.eigenvalues rfl i))-1-phase z (t.eigenvalues rfl i))*
          (t.eigenvectorBasis rfl).repr u i := by
    rw [map_sub,map_sub,map_smul,PiLp.sub_apply,PiLp.sub_apply,PiLp.smul_apply,coordinate,
      t.eigenvectorBasis_apply_self_apply,smul_eq_mul]
    rw [sub_mul,sub_mul,one_mul,← mul_assoc]
    rfl
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sq_nonneg _) (norm_nonneg _))).mp
  rw [← (t.eigenvectorBasis rfl).repr.norm_map (evolve _ _ _ - _ - _),
    ← (t.eigenvectorBasis rfl).repr.norm_map u,mul_pow,EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq,mul_sum]
  apply sum_le_sum
  intro i _
  rw [eq,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (scalar_tangent p fin (eigen_bound t c i) _) _

end ClockFlow.Fine
