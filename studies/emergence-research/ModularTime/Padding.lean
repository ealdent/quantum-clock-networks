import ModularTime.Trial

/-! Zero populations allow a common array shape for phase blocks of
different multiplicities. No physical logarithm of zero is needed. -/
namespace ModularTime
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

theorem empty_column {M : Matrix I I ℂ} (hm : M.PosSemidef)
    {i : I} (e : M i i = 0) (j : I) : M j i = 0 := by
  have h := (hm.dotProduct_mulVec_zero_iff (Pi.single i 1)).mp
    (by simp [dotProduct, Pi.single_apply, ite_mul, e])
  rw [Matrix.mulVec_single_one] at h
  exact congrFun h j

theorem mean_entry {a : Fin n → I → ℝ} {R : Block (Fin n) I} {z : Fin n → ℂ}
    (f : Frame z) (h : Calibrated a z R) (r : Fin n) (i j : I) :
    R (r,i) (r,j) = (↑(a r i * a r j) : ℂ) * (if i = j then 1 else 0) := by
  have b := congrArg (fun A : Block (Fin n) I => A (r,i) (r,j)) h.2
  have hn : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt r.isLt).ne'
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, entry, same (f.unit r),
    one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel_left₀ hn,
    dress_apply, one_apply, Prod.mk.injEq, true_and] using b

theorem normalize_all {a : Fin n → I → ℝ} {R : Block (Fin n) I}
    {z : Fin n → ℂ} (f : Frame z) (h : Calibrated a z R) :
    ∃ X : Block (Fin n) I, Seed X ∧ dress a X = R := by
  classical
  let d : Fin n × I → ℂ := fun u => if a u.1 u.2 = 0 then 1 else 0
  have pd : (diagonal d).PosSemidef := PosSemidef.diagonal (fun i => by
    change (0:ℂ) ≤ d i
    unfold d
    split <;> simp)
  let X := dress (fun r i => (a r i)⁻¹) R + diagonal d
  have zc (r i) (e : a r i = 0) (j : Fin n × I) : R j (r,i) = 0 :=
    empty_column h.1 (by simp [mean_entry f h, e]) j
  refine ⟨X, ⟨(sandwich_pos _ h.1).add pd, ?_⟩, ?_⟩
  · intro r i j
    by_cases hij : i = j
    · subst j
      by_cases e : a r i = 0
      · simp [X, d, dress_apply, e]
      · simp [X, d, dress_apply, mean_entry f h, e, mul_mul_mul_comm]
    · simp [X, dress_apply, mean_entry f h, hij]
  · ext ⟨r,i⟩ ⟨s,j⟩
    by_cases u : a r i = 0
    · rw [dress_apply, ← h.1.isHermitian.apply (r,i) (s,j), zc r i u]
      simp [u]
    by_cases v : a s j = 0
    · rw [dress_apply, zc s j v]
      simp [v]
    have l := Complex.ofReal_ne_zero.mpr u
    have k := Complex.ofReal_ne_zero.mpr v
    simp only [X, dress_apply, Matrix.add_apply, diagonal_apply, d, if_neg u, ite_self,
      add_zero, Complex.ofReal_mul, Complex.ofReal_inv]
    rw [← mul_assoc, mul_mul_mul_comm, mul_inv_cancel₀ l, mul_inv_cancel₀ k, one_mul, one_mul]

end
end ModularTime
