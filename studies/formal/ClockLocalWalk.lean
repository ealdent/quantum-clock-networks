import Formal.ClockLocalAbsorb
import Formal.ClockLocalScore
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Each term couples two adjacent addresses and applies one reversible
operation. The product of the contacts is a change of basis for the proof.
It is never a term in the generator. -/
noncomputable section
namespace ClockNetwork.LocalWalk
open LocalAbsorb LocalScore Filter
open scoped Topology Matrix.Norms.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (U : ℕ → E ≃ₗᵢ[ℂ] E)

def carry (x : E) : ℕ → E
  | 0 => x
  | j+1 => U j (carry x j)

theorem carried (x : E) (j : ℕ) : ‖carry U x j‖ = ‖x‖ := by
  induction j with
  | zero => rfl
  | succ j ih => simp [carry, ih]

def frame (x : E) (j : ℕ) := (-Complex.I)^j • carry U x j

theorem isometric (x : E) (j : ℕ) : ‖frame U x j‖ = ‖x‖ := by
  simp [frame, norm_smul, carried]

/-- The two off-diagonal contributions of -iH in the moving basis. -/
theorem towards (x : E) (j : ℕ) (a : ℂ) :
    (-Complex.I) • U j (a • frame U x j) = a • frame U x (j+1) := by
  simp only [frame, carry, map_smul, smul_smul, pow_succ]
  congr 1
  ring

theorem back (x : E) (j : ℕ) (a : ℂ) :
    (-Complex.I) • (U j).symm (a • frame U x (j+1)) = (-a) • frame U x j := by
  simp only [frame, carry, map_smul, smul_smul, pow_succ,
    LinearIsometryEquiv.symm_apply_apply]
  congr 1
  linear_combination (a * (-Complex.I)^j) * Complex.I_mul_I

/-- Squared norm of the surviving state on the whole path. -/
def live {n : ℕ} (x : E) (t : ℝ) (i : Site n) :=
  (flow n t i 0 : ℂ) • frame U x i.val

theorem mass (n : ℕ) (x : E) (hx : ‖x‖ = 1) (t : ℝ) :
    ∑ i : Site n, ‖live U x t i‖^2 = survival n t := by
  simp [survival, live, norm_smul, isometric, hx, sq_abs]

/-- The common jump gives precisely the same conditional payload at every
capture time. No division by a possibly vanishing flux. -/
theorem flux (n : ℕ) (x : E) (t : ℝ) (P : E →ₗ[ℂ] E) :
    2 * ‖P (live U x t (Fin.last n))‖^2 =
      2 * (flow n t (Fin.last n) 0)^2 * ‖P (carry U x n)‖^2 := by
  simp [live, frame, norm_smul, mul_pow, sq_abs, mul_assoc]

/-- Integration for any fixed linear detector, including the identity. -/
theorem accumulated (n : ℕ) (x : E) (P : E →ₗ[ℂ] E) (t : ℝ) :
    (∫ s in (0:ℝ)..t, 2 * ‖P (live U x s (Fin.last n))‖^2) =
      (1 - survival n t) * ‖P (carry U x n)‖^2 := by
  let g := fun s => (1 - survival n s) * ‖P (carry U x n)‖^2
  have hg (s : ℝ) : HasDerivAt g (2 * ‖P (live U x s (Fin.last n))‖^2) s := by
    rw [flux]
    simpa [g] using ((loss n s).const_sub 1).mul_const (‖P (carry U x n)‖^2)
  have cont : Continuous (fun s => 2 * ‖P (live U x s (Fin.last n))‖^2) := by
    simp_rw [flux]
    have e : Continuous (fun s => flow n s (Fin.last n) 0) :=
      continuous_iff_continuousAt.mpr fun s => by
        have h : HasDerivAt (flow n) (flow n s * generator n) s := hasDerivAt_exp_smul_const _ _
        exact (entry_deriv n h (Fin.last n) 0).continuousAt
    exact (continuous_const.mul (e.pow 2)).mul continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg s)
    (cont.intervalIntegrable _ _)]
  simp [g, survival_initial]

/-- A stationary transient block of a density matrix must vanish. This is
the block in the basis with the prefix unitaries and phases removed. -/
theorem no_live_block {n : ℕ} (ρ : Site n → Site n → ℂ)
    (fixed : ∀ t i j, (∑ k, ∑ l, (flow n t i k : ℂ) * ρ k l * (flow n t j l : ℂ)) = ρ i j)
    (i j : Site n) : ρ i j = 0 := by
  have vanish (k l : Site n) :
      Tendsto (fun t => (flow n t i k : ℂ) * ρ k l * (flow n t j l : ℂ)) atTop (𝓝 0) := by
    simpa using (((columns n k i).ofReal.mul_const (ρ k l)).mul (columns n l j).ofReal)
  have h := tendsto_finset_sum Finset.univ (fun k _ =>
    tendsto_finset_sum Finset.univ (fun l _ => vanish k l))
  simp only [fixed, Finset.sum_const_zero] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

theorem finite_margin {t a b : ℝ} (ht : 464 ≤ t) (ha : a ≤ 2) (hb : 0 ≤ b) :
    OrderBound.mix (survival 14 t) a (total 0 (7/25) (24/25)) < 7/4 ∧
    7/4 < OrderBound.mix (survival 14 t) b (total 1 (7/25) (24/25)) := by
  apply early (survival_nonneg _ _) _ ha hb
  have hp : 0 < t := by linarith
  refine (tail 14 hp).trans ?_
  rw [div_le_iff₀ (by positivity)]
  norm_num
  linarith

end ClockNetwork.LocalWalk
