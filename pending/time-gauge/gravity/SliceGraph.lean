import SliceGraphBase

/-! # Energy-domain stability under a bounded kick -/
noncomputable section
namespace ADM.Slice.Hamiltonian
open Pair
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (K : Hamiltonian E) {Z V A B : Op E}

/-- The correction B to the graph action of A occurs once at each position
in a power. No domain assumption on B is used. -/
theorem power_action
    (h : ∀ x : ↥K.D, ∃ y : ↥K.D, y.val = A x.val ∧ K.H y = A (K.H x) + B x.val)
    (hc : Commute A B) (x : ↥K.D) (n : ℕ) :
    ∃ y : ↥K.D, y.val = (A^(n+1)) x.val ∧
      K.H y = (A^(n+1)) (K.H x) + ((n+1 : ℕ) : ℂ) • (A^n) (B x.val) := by
  induction n with
  | zero => simpa using h x
  | succ n ih =>
    obtain ⟨y,hy,hH⟩ := ih
    obtain ⟨z,hz,hK⟩ := h y
    refine ⟨z, ?_, ?_⟩
    · rw [hz,hy,pow_succ' A (n+1),ContinuousLinearMap.mul_apply]
    · have hb : B ((A^(n+1)) x.val) = (A^(n+1)) (B x.val) := by
        rw [← ContinuousLinearMap.mul_apply, ← (hc.pow_left (n+1)).eq,
          ContinuousLinearMap.mul_apply]
      have hs (v : E) : A ((A^n) v) = (A^(n+1)) v := by
        rw [pow_succ' A n, ContinuousLinearMap.mul_apply]
      rw [hK,hy,hH,map_add,map_smul,hb,hs,pow_succ' A (n+1),
        ContinuousLinearMap.mul_apply, Nat.cast_succ (n+1), add_smul, one_smul, add_assoc]

private theorem exp_pairing (A : Op E) (u v : E) :
    HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * ⟪u, (A^n) v⟫_ℂ)
      ⟪u, NormedSpace.exp ℂ A v⟫_ℂ := by
  have h := (innerSL ℂ u).hasSum ((ContinuousLinearMap.apply ℂ E v).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) A))
  simpa only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply,
    map_smul, smul_eq_mul] using h

private theorem shifted_coefficient (n : ℕ) (z : ℂ) :
    ((n+1).factorial : ℂ)⁻¹ * (((n+1:ℕ) : ℂ) * z) = (n.factorial : ℂ)⁻¹ * z := by
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_assoc,
      inv_mul_cancel_left₀ (by exact_mod_cast Nat.succ_ne_zero n)]

/-- Exponentiation of a bounded graph action with commuting correction.
The exponential series is taken only in scalar pairings, so this argument
never applies the unbounded operator to a limit outside its domain. -/
theorem exp_action
    (h : ∀ x : ↥K.D, ∃ y : ↥K.D, y.val = A x.val ∧ K.H y = A (K.H x) + B x.val)
    (hc : Commute A B) (x : ↥K.D) :
    ∃ y : ↥K.D, y.val = NormedSpace.exp ℂ A x.val ∧
      K.H y = NormedSpace.exp ℂ A (K.H x + B x.val) := by
  apply K.maximal
  intro u
  have hd := (hasSum_nat_add_iff' 1).mpr
    ((exp_pairing A (K.H u) x.val).sub (exp_pairing A u.val (K.H x)))
  simp only [Finset.sum_range_one, pow_zero, ContinuousLinearMap.one_apply,
    K.symm u x, sub_self, sub_zero] at hd
  have hh : ⟪K.H u, NormedSpace.exp ℂ A x.val⟫_ℂ -
      ⟪u.val, NormedSpace.exp ℂ A (K.H x)⟫_ℂ =
      ⟪u.val, NormedSpace.exp ℂ A (B x.val)⟫_ℂ := by
    apply hd.unique
    convert exp_pairing A u.val (B x.val) using 1
    funext n
    obtain ⟨y,hy,hH⟩ := K.power_action h hc x n
    rw [← hy, K.symm u y, hH, inner_add_right, inner_smul_right,
      mul_add, add_sub_cancel_left, shifted_coefficient]
  rw [map_add, inner_add_right, add_comm]
  exact sub_eq_iff_eq_add.mp hh

theorem kick_action
    (h : ∀ x : ↥K.D, ∃ y : ↥K.D, y.val = Z x.val ∧
      K.H y = Z (K.H x) - Complex.I • V x.val)
    (hc : Commute Z V) (x : ↥K.D) (a : ℝ) :
    ∃ y : ↥K.D, y.val = kick a Z x.val ∧
      K.H y = kick a Z (K.H x + (a:ℂ) • V x.val) := by
  unfold kick
  rw [NormedSpace.exp_eq_exp ℝ ℂ]
  apply K.exp_action (B := (a:ℂ) • V) _ ((hc.smul_left _).smul_right _) x
  intro w
  obtain ⟨y,hy,hH⟩ := h w
  refine ⟨(Complex.I * (a:ℂ)) • y, ?_, ?_⟩
  · rw [Submodule.coe_smul_of_tower, hy, ContinuousLinearMap.smul_apply]
  · rw [map_smul, hH, smul_sub, smul_smul, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, mul_right_comm, Complex.I_mul_I,
      neg_one_mul, neg_smul, sub_neg_eq_add]

#print axioms power_action
#print axioms exp_action
#print axioms kick_action

end ADM.Slice.Hamiltonian
