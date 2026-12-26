import ClockFlow.FluxForm
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! A diagonal real population plus a purely imaginary skew
correction. A row budget suffices for positivity. -/
noncomputable section
namespace ClockFlow.Flux
open Matrix Finset
open scoped ComplexOrder ComplexConjugate
variable {I : Type*} [Fintype I]

def Budget (p : I → ℝ) (A : Edge I) := ∀ i, ∑ j, |A i j| ≤ p i

def phaseBlock [DecidableEq I] (p : I → ℝ) (A : Edge I) : Obs I :=
  diagonal (fun i => (p i : ℂ)) + Matrix.of (fun i j => Complex.I * A i j)

variable {A : Edge I} {p : I → ℝ}

theorem Budget.nonneg (b : Budget p A) (i : I) : 0 ≤ p i :=
  le_trans (sum_nonneg fun _ _ => abs_nonneg _) (b i)

theorem Budget.peak (b : Budget p A) (x : I → ℂ) (i : I)
    (maximal : ∀ j, ‖x j‖ ≤ ‖x i‖) :
    ‖∑ j, Complex.I * A i j * x j‖ ≤ p i * ‖x i‖ := by
  apply le_trans (norm_sum_le _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_right (b i) (norm_nonneg _))
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (maximal j) (abs_nonneg _)

variable [DecidableEq I]

omit [Fintype I] in
theorem block_herm (p : I → ℝ) (h : Skew A) : (phaseBlock p A).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  by_cases t : i=j
  · subst j
    simp [phaseBlock,skew_diag h]
  simp [phaseBlock,t,Ne.symm t,h i j]

theorem Budget.eigen (b : Budget p A) (x : I → ℂ) (ne : x ≠ 0) {r : ℝ}
    (eig : phaseBlock p A *ᵥ x = r • x) : 0 ≤ r := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  obtain ⟨i,_,m⟩ := exists_max_image (univ : Finset I) (fun k => ‖x k‖) ⟨j,mem_univ j⟩
  have pos : 0 < ‖x i‖ := (norm_pos_iff.mpr hj).trans_le (m j (mem_univ j))
  have e := congrFun eig i
  rw [phaseBlock,add_mulVec,Pi.add_apply,mulVec_diagonal,Pi.smul_apply,
    Complex.real_smul,mulVec,dotProduct] at e
  have y : ∑ j, Complex.I * A i j * x j = ((r - p i : ℝ) : ℂ) * x i := by
    rw [Complex.ofReal_sub,sub_mul]
    exact eq_sub_of_add_eq' e
  have t := b.peak x i (fun k => m k (mem_univ k))
  rw [y,norm_mul,Complex.norm_real,Real.norm_eq_abs] at t
  have l := (neg_le_abs (r-p i)).trans (le_of_mul_le_mul_right t pos)
  linarith

theorem block_positive (h : Skew A) (b : Budget p A) : (phaseBlock p A).PosSemidef := by
  have u := block_herm p h
  apply u.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  apply b.eigen _ _ (u.mulVec_eigenvectorBasis i)
  intro z
  apply u.eigenvectorBasis.orthonormal.ne_zero i
  apply PiLp.ext
  exact fun k => congrFun z k

end ClockFlow.Flux
