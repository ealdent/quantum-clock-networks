import ClockFlow.WordWrite

/-! Energy audit of a local instrument. Its adjoint action on the
total excess energy is a scalar contraction with a clear probability. -/
noncomputable section
namespace ClockFlow.Rungs
open Matrix Finset Cells
open scoped ComplexConjugate
variable {n : ℕ} {L : Type*} [Fintype L]

theorem row_sector (k : Fin n) (M : Qubit) (p : Preserves (onSite k M)) :
    flat (2^n)*onSite k M = M false false • flat (2^n) := by
  have q := (local_preserves k M).mp p
  apply Matrix.ext
  intro i j
  simp only [mul_apply,smul_apply,smul_eq_mul,flat,of_apply,← mul_sum,column_site,q,
    neg_zero,ite_self,add_zero]
  exact mul_comm _ _

theorem branch_energy (k : Fin n) (M : Qubit) (p : Preserves (onSite k M)) :
    (onSite k M)ᴴ * flat (2^n) * onSite k M = (↑(‖M false false‖^2):ℂ) • flat (2^n) := by
  have h := row_sector k M p
  have g := congrArg Matrix.conjTranspose h
  simp only [conjTranspose_mul,conjTranspose_smul,(flat_herm _).eq] at g
  rw [Matrix.mul_assoc,h,Matrix.mul_smul,g,smul_smul,← starRingEnd_apply,
    Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem write_cost (k : Fin n) (K : L → Qubit)
    (c : Complete K) (p : ∀ u, Preserves (onSite k (K u))) :
    (∑ u, (onSite k (K u))ᴴ * flat (2^n) * onSite k (K u)) =
      ((1:ℂ) - prob K true false) • flat (2^n) := by
  have w := stochastic c false
  simp only [Fintype.sum_bool] at w
  have z : (1:ℂ) - prob K true false = prob K false false := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,show 1-prob K true false=prob K false false by
      linarith only [w]]
  rw [z]
  simp only [branch_energy k _ (p _),← Finset.sum_smul,prob,Complex.ofReal_sum]

theorem conserve_iff (k : Fin n) (K : L → Qubit)
    (c : Complete K) (p : ∀ u, Preserves (onSite k (K u))) :
    (∑ u, (onSite k (K u))ᴴ * flat (2^n) * onSite k (K u)) = flat (2^n) ↔
    ∀ u, K u true false = 0 := by
  rw [write_cost k K c p]
  constructor
  · intro g u
    let i : Fin (2^n) := ⟨0,by positivity⟩
    have a := congrArg (fun M : Op (2^n) => M i i) g
    simp only [smul_apply,smul_eq_mul,flat,of_apply] at a
    have b := mul_right_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr
      (by positivity : 2^n≠(0:ℕ)))) (a.trans (one_mul _).symm)
    have z : prob K true false = 0 := by simpa using b
    by_contra e
    exact ((positive K true false).mpr ⟨u,e⟩).ne z.symm
  intro h
  simp [prob,h]

end ClockFlow.Rungs
