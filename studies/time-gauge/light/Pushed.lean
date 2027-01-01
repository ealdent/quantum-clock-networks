import Ownstate
import Samepitch

/- **What acts on the own state of the matter.** An operator `A` leaves the state `q` alone if `A q` is a multiple of `q`. `pushed A q` is the rest, so it says how much `A` does to the state. For matter with finitely many levels this rest can be read off from finitely many quantities (`pushed_le`). -/
namespace Pushed
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Friedmann (step step_at)
open Standstill

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

/-- What the operator `A` does to the state `q`, apart from a multiple of `q`. -/
noncomputable def pushed (A : Q →L[ℂ] Q) (q : Q) : Q := A q - ⟪q, A q⟫_ℂ • q

theorem pushed_across {q : Q} (one : ‖q‖ = 1) (A : Q →L[ℂ] Q) : ⟪pushed A q, q⟫_ℂ = 0 := by
  rw [pushed, inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, one, inner_conj_symm]
  simp

theorem pushed_self {q : Q} (one : ‖q‖ = 1) (A : Q →L[ℂ] Q) : ⟪pushed A q, A q⟫_ℂ = ((‖pushed A q‖ ^ 2 : ℝ) : ℂ) := by
  have e : A q = pushed A q + ⟪q, A q⟫_ℂ • q := by rw [pushed, sub_add_cancel]
  conv_lhs => rw [e]
  rw [inner_add_right, inner_smul_right, pushed_across one, mul_zero, add_zero, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem pushed_smul (c : ℂ) (A : Q →L[ℂ] Q) (q : Q) : pushed (c • A) q = c • pushed A q := by
  rw [pushed, pushed, ContinuousLinearMap.smul_apply, inner_smul_right, smul_sub, smul_smul]

/-- A constant energy pushes nothing. -/
theorem pushed_const {q : Q} (one : ‖q‖ = 1) (e : ℂ) (A : Q →L[ℂ] Q) : pushed (e • 1 + A) q = pushed A q := by
  rw [pushed, pushed, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, one, add_smul]
  simp

/-- `A` leaves the state alone exactly if nothing is left. -/
theorem pushed_zero {A : Q →L[ℂ] Q} {q : Q} (one : ‖q‖ = 1) : pushed A q = 0 ↔ ∃ c : ℂ, A q = c • q := by
  refine ⟨fun h => ⟨_, sub_eq_zero.mp h⟩, fun ⟨c, h⟩ => ?_⟩
  rw [pushed, h, inner_smul_right, inner_self_eq_norm_sq_to_K, one]
  simp

/-- The means of the state see what is left. -/
theorem seen {q : Q} (one : ‖q‖ = 1) (A : Q →L[ℂ] Q) : ⟪q, acts A (step (pushed A q) q) q⟫_ℂ = -((‖pushed A q‖ ^ 2 : ℝ) : ℂ) := by
  rw [acts, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, step_at, step_at, pushed_across one, zero_smul, map_zero, zero_sub, inner_neg_right, inner_smul_right, pushed_self one, inner_self_eq_norm_sq_to_K, one]
  simp

theorem acts_sum {ι : Type*} (s : Finset ι) (A : Q →L[ℂ] Q) (c : ι → ℂ) (F : ι → Q →L[ℂ] Q) : acts A (∑ i ∈ s, c i • F i) = ∑ i ∈ s, c i • acts A (F i) := by
  rw [acts, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [acts, mul_smul_comm, smul_mul_assoc, smul_sub]

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ Q)

/-- Every step is a sum of the steps between the states of a basis. -/
theorem step_sum (u v : Q) : step u v = ∑ p : ι × ι, (⟪u, b p.1⟫_ℂ * ⟪b p.2, v⟫_ℂ) • step (b p.1) (b p.2) := ContinuousLinearMap.ext fun x => by
  rw [step_at, ContinuousLinearMap.sum_apply, Fintype.sum_prod_type]
  have e : ∀ m n, ((⟪u, b m⟫_ℂ * ⟪b n, v⟫_ℂ) • step (b m) (b n)) x = (⟪u, b m⟫_ℂ * ⟪b m, x⟫_ℂ) • (⟪b n, v⟫_ℂ • b n) := fun m n => by
    rw [ContinuousLinearMap.smul_apply, step_at, smul_smul, smul_smul]
    congr 1
    ring
  simp only [e, ← Finset.smul_sum]
  rw [← Finset.sum_smul, OrthonormalBasis.sum_inner_mul_inner, OrthonormalBasis.sum_repr' b v]

theorem basis_small {u v : Q} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖step u v‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
  rw [step_at, norm_smul, hv, mul_one, one_mul]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [hu, one_mul])

/-- **What `A` does to a state can be read off from finitely many quantities**: the steps between the states of a basis. -/
theorem pushed_le {q : Q} (one : ‖q‖ = 1) (A : Q →L[ℂ] Q) : ‖pushed A q‖ ≤ ∑ p : ι × ι, ‖⟪q, acts A (step (b p.1) (b p.2)) q⟫_ℂ‖ := by
  by_cases z : ‖pushed A q‖ = 0
  · rw [z]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have pos := lt_of_le_of_ne (norm_nonneg _) (Ne.symm z)
  refine le_of_mul_le_mul_left ?_ pos
  have h := congrArg norm (seen one A)
  rw [step_sum b, acts_sum, ContinuousLinearMap.sum_apply, inner_sum, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), sq] at h
  rw [← h, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [ContinuousLinearMap.smul_apply, inner_smul_right, norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (pushed A q) (b p.1)
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (b p.2) q
  rw [b.norm_eq_one, mul_one] at h1
  rw [b.norm_eq_one, one, mul_one] at h2
  exact (mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)

#print axioms pushed_across
#print axioms pushed_self
#print axioms pushed_smul
#print axioms pushed_const
#print axioms pushed_zero
#print axioms seen
#print axioms acts_sum
#print axioms step_sum
#print axioms basis_small
#print axioms pushed_le
end Pushed
