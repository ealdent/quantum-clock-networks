import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases

/-!
# Three Hessian tests exclude a positive structure matrix

The equations here are four entries of each of three bracket tests.
They use only real matrix entries and allow singular internal mixing.
The field calculation deriving them is in SignatureFields.
-/

noncomputable section
namespace ElectricSignature
open Matrix

abbrev Index := Fin 3
abbrev Mat := Matrix Index Index ℝ
def next (k : Index) : Index := ![1, 2, 0] k
def prev (k : Index) : Index := ![2, 0, 1] k

theorem next_prev (k : Index) : next (prev k) = k := by fin_cases k <;> rfl
theorem prev_prev (k : Index) : prev (prev k) = next k := by fin_cases k <;> rfl
theorem prev_ne (k : Index) : prev k ≠ k := by fin_cases k <;> decide

/-- Necessary conditions from the commutator with the Hessian in direction k.
    M is the internal mixing and Q the candidate Lorentzian structure matrix. -/
structure Tests (M Q : Mat) : Prop where
  left : ∀ k, Q k k = M (next k) (prev k) ^ 2 - M (next k) (next k) * M (prev k) (prev k)
  right : ∀ k, Q k k = M (prev k) (next k) ^ 2 - M (prev k) (prev k) * M (next k) (next k)
  transverse : ∀ k, M (next k) (next k) * (M (prev k) (next k) - M (next k) (prev k)) = 0
  longitudinal : ∀ k, Q (prev k) k =
    M k (prev k) * M (next k) (next k) - M k (next k) * M (prev k) (next k)

variable {M Q : Mat}

private theorem symm_Q (symQ : Q.IsHermitian) (i j : Index) : Q i j = Q j i := by
  simpa only [star_trivial] using symQ.apply j i

private theorem cyclic_det (Q : Mat) (symQ : Q.IsHermitian) (k : Index) :
    Q.det =
      Q k k * Q (next k) (next k) * Q (prev k) (prev k)
        - Q k k * Q (prev k) (next k) ^ 2
        - Q (prev k) (prev k) * Q k (next k) ^ 2
        + 2 * Q k (next k) * Q (prev k) (next k) * Q (prev k) k
        - Q (next k) (next k) * Q (prev k) k ^ 2 := by
  rw [det_fin_three]
  fin_cases k <;> simp [next, prev, symm_Q symQ 0 2, symm_Q symQ 1 0, symm_Q symQ 2 1] <;> ring

/-- With a zero diagonal, the corresponding two-coordinate restriction of Q
    has determinant zero and its full determinant is a negative square. -/
theorem zero_diagonal (h : Tests M Q) (symQ : Q.IsHermitian) (k : Index)
    (z : M (next k) (next k) = 0) :
    Q.det = -(M k (next k) * Q k (next k) + M (prev k) (next k) * Q (prev k) (next k)) ^ 2 := by
  have rr := h.left (prev k)
  rw [next_prev, prev_prev] at rr
  rw [cyclic_det Q symQ k, h.right k, rr, h.longitudinal k, z]
  ring

/-- In the symmetric branch the candidate shift matrix is fixed completely. -/
theorem forced (h : Tests M Q) (symQ : Q.IsHermitian)
    (symM : ∀ k, M (prev k) (next k) = M (next k) (prev k)) : Q = -M.adjugate := by
  have d0 := h.left 0
  have d1 := h.left 1
  have d2 := h.left 2
  have l0 := h.longitudinal 0
  have l1 := h.longitudinal 1
  have l2 := h.longitudinal 2
  have s0 := symM 0
  have s1 := symM 1
  have s2 := symM 2
  simp [next, prev] at d0 d1 d2 l0 l1 l2 s0 s1 s2
  rw [Matrix.adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symm_Q symQ 0 2, symm_Q symQ 1 0, symm_Q symQ 2 1,
      d0, d1, d2, l0, l1, l2, s0, s1, s2] <;> ring

/-- No invertibility or sign restriction on M or Q is used here. -/
theorem determinant (h : Tests M Q) (symQ : Q.IsHermitian) : ∃ z : ℝ, Q.det = -z ^ 2 := by
  by_cases hd : ∀ k, M (next k) (next k) ≠ 0
  · have hm : ∀ k, M (prev k) (next k) = M (next k) (prev k) :=
      fun k => sub_eq_zero.mp ((mul_eq_zero.mp (h.transverse k)).resolve_left (hd k))
    refine ⟨M.det, ?_⟩
    rw [forced h symQ hm, det_neg, det_adjugate, Fintype.card_fin]
    norm_num
  · push_neg at hd
    obtain ⟨k, hk⟩ := hd
    exact ⟨_, zero_diagonal h symQ k hk⟩

theorem no_positive (h : Tests M Q) : ¬ Q.PosDef := by
  intro pos
  obtain ⟨z, hz⟩ := determinant h pos.isHermitian
  exact pos.det_pos.not_ge (hz.trans_le (neg_nonpos.mpr (sq_nonneg z)))

#print axioms zero_diagonal
#print axioms forced
#print axioms determinant
#print axioms no_positive
end ElectricSignature
