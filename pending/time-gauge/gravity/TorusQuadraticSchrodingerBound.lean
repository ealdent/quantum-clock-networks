import TorusQuadraticAction
import TorusQuadraticCoreOperator

/-! # Uniform number-graph bound for the finite-site Hamiltonian cutoffs -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (Fock basis basis_left basis_right)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap raised)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {s c t a k ε : ℝ} {x y : Space} {n m N : ℕ} {A : Finset Site} {i : Site}
open AntiWick.Infinite.Occupation (fock_mass)
open Essential (hamiltonian Weak stop stop_tendsto stop_cap)
namespace Schrodinger

theorem countPlus_W (j : AllMode) (N : ℕ) (x : Space) :
    ‖countPlus j N x‖ ≤ ‖W N x‖ := by
  refine le_of_sq_le_sq (hasSum_le (fun μ => ?_) (fock_mass _) (fock_mass _)) (norm_nonneg _)
  rw [countPlus_apply]
  split
  next h =>
    rw [norm_mul,← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,
      Complex.norm_real,Real.norm_of_nonneg (by positivity),W_apply_norm,weight_card h]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      (add_le_add_right (Nat.cast_le.mpr (Multiset.count_le_card _ _)) _) (norm_nonneg _)) _
  next => simp

theorem block_W (s c : ℝ) (i : Site) (N : ℕ) (t : ℝ) (x : Space) :
    ‖block s c i N t x‖ ≤ sizeAt s c i t * ‖W N x‖ := by
  simp only [block,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add (countPlus_W _ _ _) (countPlus_W _ _ _))) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add (link_W _ _ _) (adjoint_link_W _ _ _)))
      (abs_nonneg _))).trans_eq ?_
  unfold sizeAt
  ring

theorem core_W (s c : ℝ) (A : Finset Site) (a : ℝ) :
    ∃ C > (0:ℝ), ∀ (N : ℕ) (t : ℝ), |t| ≤ a → ∀ x : Space,
      ‖core s c A N t x‖ ≤ C * ‖W N x‖ := by
  have h : Continuous (fun t => ∑ i ∈ A, sizeAt s c i t) := by
    unfold sizeAt Pair.A Pair.B
    fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=-a) (b:=a)).exists_bound_of_continuousOn h.continuousOn
  refine ⟨|C|+1,by positivity,fun N t ht x => ?_⟩
  have he := hC t (abs_le.mp ht)
  rw [Real.norm_eq_abs] at he
  rw [core,ContinuousLinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => block_W s c i N t x).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (he.trans
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)))) (norm_nonneg _)

/-- Applying one plus total particle number to a regular input, on its
natural domain. -/
def weighted (x : Space) (hx : regular x) : Space :=
  ⟨fun μ => Complex.ofReal ((μ.card:ℝ)+1) * x μ,memℓp_gen (by
    have h : Summable (fun μ : AllOcc => ‖Complex.ofReal ((μ.card:ℝ)+1) * x μ‖^2) := by
      refine ((regular_iff x).mp hx).congr fun μ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),mul_pow]
    simpa using h)⟩

theorem weighted_apply (hx : regular x) (μ : AllOcc) :
    ‖weighted x hx μ‖ = ((μ.card:ℝ)+1)*‖x μ‖ := by
  change ‖Complex.ofReal ((μ.card:ℝ)+1) * x μ‖ = _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

theorem tail_bound (hx : regular x) (n N : ℕ) :
    ‖W N (x-stop n x)‖ ≤ ‖weighted x hx - stop n (weighted x hx)‖ := by
  refine le_of_sq_le_sq (hasSum_le (fun μ => ?_) (fock_mass _) (fock_mass _)) (norm_nonneg _)
  rw [W_apply_norm,lp.coeFn_sub,lp.coeFn_sub,Pi.sub_apply,Pi.sub_apply,
    Essential.stop_apply,Essential.stop_apply]
  by_cases hμ : μ.card ≤ 2*n
  · simp [hμ]
  rw [if_neg hμ,if_neg hμ,sub_zero,sub_zero,weighted_apply]
  exact pow_le_pow_left₀ (mul_nonneg (weight_pos _ _).le (norm_nonneg _))
    (mul_le_mul_of_nonneg_right
      (add_le_add_right (Nat.cast_le.mpr (min_le_right _ _)) _) (norm_nonneg _)) _

#print axioms core_W
#print axioms tail_bound

end Schrodinger

end ADM.Quantum.Osgood.Quadratic
