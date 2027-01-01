import TorusQuadraticCoreOps
import TorusUnitaryEvolution

/-! # Truncated total particle weight on the whole ambient Fock space -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Real (exp)
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c r t : ℝ} {A : Finset Site}
  {x y : Space} {n N d : ℕ} {μ : AllOcc}

def corePath (s c : ℝ) (A : Finset Site) (N : ℕ) : TorusUnitary.Path Space where
  H := core s c A N
  continuous := core_continuous s c A N
  hermitian t := core_sa s c A N t

/-- A bounded approximation from below to one plus the total particle number. -/
def weight (N : ℕ) (μ : AllOcc) : ℝ := ((min N μ.card : ℕ):ℝ) + 1

theorem weight_pos (N : ℕ) (μ : AllOcc) : 0 < weight N μ := by
  unfold weight
  positivity

theorem weight_le (N : ℕ) (μ : AllOcc) : weight N μ ≤ (N:ℝ)+1 :=
  add_le_add_right (Nat.cast_le.mpr (min_le_left _ _)) _

theorem weight_card (h : μ.card ≤ N) : weight N μ = (μ.card:ℝ)+1 := by
  rw [weight,min_eq_right h]

private theorem weighted_sq (N : ℕ) (x : Space) (μ : AllOcc) :
    ‖(weight N μ:ℂ) * x μ‖^2 ≤ ((N:ℝ)+1)^2 * ‖x μ‖^2 := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_pos N μ).le,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (weight_pos N μ).le (weight_le N μ) 2) (sq_nonneg _)

private def weightedVector (N : ℕ) (x : Space) : Space :=
  ⟨fun μ => (weight N μ:ℂ) * x μ,memℓp_gen (by
    have h := Summable.of_nonneg_of_le (fun μ => sq_nonneg _)
      (weighted_sq N x) ((fock_mass x).summable.mul_left _)
    simpa using h)⟩

def W (N : ℕ) : Space →L[ℂ] Space :=
  LinearMap.mkContinuous
    ({ toFun := weightedVector N
       map_add' := by
         intro x y
         apply lp.ext
         funext μ
         exact mul_add (weight N μ:ℂ) (x μ) (y μ)
       map_smul' := by
         intro z x
         apply lp.ext
         funext μ
         exact mul_left_comm (weight N μ:ℂ) z (x μ) } : Space →ₗ[ℂ] Space)
    ((N:ℝ)+1) (fun x => by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow]
      exact hasSum_le (weighted_sq N x) (fock_mass (weightedVector N x))
        ((fock_mass x).mul_left _))

theorem W_apply (N : ℕ) (x : Space) (μ : AllOcc) :
    W N x μ = (weight N μ:ℂ) * x μ := rfl

theorem W_apply_norm (N : ℕ) (x : Space) (μ : AllOcc) :
    ‖W N x μ‖ = weight N μ * ‖x μ‖ := by
  rw [W_apply,norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_pos N μ).le]

theorem W_mass (N : ℕ) (x : Space) :
    HasSum (fun μ => (weight N μ)^2 * ‖x μ‖^2) (‖W N x‖^2) :=
  (fock_mass _).congr_fun fun μ => by rw [W_apply_norm,mul_pow]

#print axioms corePath
#print axioms W_mass
end ADM.Quantum.Osgood.Quadratic
