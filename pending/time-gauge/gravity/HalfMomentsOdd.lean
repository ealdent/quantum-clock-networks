import HalfMomentsRadial

/-!
# Algebraic absence of odd moments

For an even exponent m, compare coefficients of two degree-m
matrix elements along t + cos(x). Their equality for all t > 1
is a polynomial identity, including at the origin. The even
coefficients propagate the zero constant term to the leading one.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Moments
open TorusSpace Polynomial
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 225000
set_option maxHeartbeats 1100000

private abbrev U := field (1 : R)
private abbrev V := field (cs 0)

private def line (ℓ : P →ₗ[ℂ] ℂ) (a : P) (m : ℕ) : ℂ[X] :=
  ∑ i ∈ Finset.range (m+1), C ((m.choose i : ℂ) * ℓ (a * (U^i * V^(m-i)))) * X^i

private theorem line_coeff (ℓ : P →ₗ[ℂ] ℂ) (a : P) (m i : ℕ) (hi : i ≤ m) :
    (line ℓ a m).coeff i = (m.choose i : ℂ) * ℓ (a * (U^i * V^(m-i))) := by
  simp only [line,finset_sum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,
    Finset.mem_range,if_pos (Nat.lt_succ_of_le hi)]

private theorem line_eval (ℓ : P →ₗ[ℂ] ℂ) (a : P) (m : ℕ) (t : ℂ) :
    (line ℓ a m).eval t = ℓ (a * (t • U + V)^m) := by
  have hcast (p : P) (r : ℕ) : p * (r:P) = (r:ℂ) • p := by
    rw [Nat.cast_smul_eq_nsmul,nsmul_eq_mul,mul_comm]
  rw [line,eval_finset_sum,add_pow,Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul,eval_C,eval_pow,eval_X,hcast,smul_pow,smul_mul_assoc,mul_smul_comm,
    mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

variable {ℓ : P →ₗ[ℂ] ℂ}

private theorem ray_poly (H : Invariant ℓ) (m : ℕ) :
    line ℓ U m = X * (C 2 * line ℓ V m) := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hinj : Function.Injective (fun n : ℕ => (n : ℂ) + 2) := by
    intro i j e
    exact_mod_cast add_right_cancel e
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨n,rfl⟩
  change (line ℓ U m).eval ((n:ℂ)+2) = _
  rw [line_eval,eval_mul,eval_X,eval_mul,eval_C,line_eval,← mul_assoc,mul_comm _ (2:ℂ)]
  have e := H.ray m (show 1 < (n:ℝ)+2 by linarith [(Nat.cast_nonneg (α := ℝ) n)])
  push_cast at e
  exact e

private theorem odd_slot (H : Invariant ℓ) (m k : ℕ) (hk : 2*k ≤ m) :
    ℓ (U * (U^(2*k) * V^(m-2*k))) = 0 := by
  have eq := ray_poly H m
  induction k with
  | zero =>
    have h := congrArg (fun p : ℂ[X] => p.coeff 0) eq
    dsimp only at h
    rw [coeff_X_mul_zero,line_coeff _ _ _ _ (Nat.zero_le m),Nat.choose_zero_right,
      Nat.cast_one,one_mul] at h
    exact h
  | succ k ih =>
    have h := congrArg (fun p : ℂ[X] => p.coeff (2*k+1+1)) eq
    dsimp only at h
    have hle : 2*k+1+1 ≤ m := by omega
    have he : 2*(k+1) = 2*k+1+1 := by omega
    rw [line_coeff _ _ _ _ hle,coeff_X_mul,coeff_C_mul,
      line_coeff _ _ _ _ (by omega)] at h
    have hz : V * (U^(2*k+1) * V^(m-(2*k+1))) = U * (U^(2*k) * V^(m-2*k)) := by
      have he' : m-2*k = m-(2*k+1)+1 := by omega
      rw [he',pow_succ',pow_succ' V]
      ring
    rw [hz,ih (by omega),mul_zero,mul_zero] at h
    rw [he]
    exact (mul_eq_zero.mp h).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne')

theorem Invariant.odd (H : Invariant ℓ) (n : ℕ) : ℓ (field 1 ^ (2*n+1)) = 0 := by
  have h := odd_slot H (2*n) n le_rfl
  rw [Nat.sub_self,pow_zero,mul_one,← pow_succ'] at h
  exact h

#print axioms Invariant.odd
end ADM.Quantum.HalfFock.Moments
