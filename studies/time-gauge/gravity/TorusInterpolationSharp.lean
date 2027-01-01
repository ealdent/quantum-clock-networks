import TorusInterpolationExponent

/-! # The endpoint exponent fails even for the zeroth derivative

Small multiples of growing powers of a cosine concentrate near its two
extrema. The rescaling can make every fixed derivative uniformly bounded,
but cannot change the ratio of the uniform norm to the L² norm.
-/
noncomputable section
namespace ADM.Quantum.TorusInterpolation
open TorusSpace TorusSpace.KernelTrace

variable {ι : Type}

set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000

private theorem normalize (A : ℕ → R) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ ∀ js : Word, ∃ C : ℝ,
      ∀ i x, |eval x (Contact.partials js (a i • A i))| ≤ C := by
  obtain ⟨W,hW⟩ := exists_surjective_nat Word
  let m (k n : ℕ) := Real.sqrt (traceConstant * mass (Contact.partials (W k) (A n)))
  have hm (k n : ℕ) : 0 ≤ m k n := Real.sqrt_nonneg _
  have hp (k n : ℕ) (x : Point) : |eval x (Contact.partials (W k) (A n))| ≤ m k n := by
    apply le_of_sq_le_sq _ (hm k n)
    rw [sq_abs,show m k n ^ 2 = _ from Real.sq_sqrt
      (mul_nonneg traceConstant_pos.le (mass_nonneg (Contact.partials (W k) (A n))))]
    exact point_bound _ _
  let D (n : ℕ) := 1 + ∑ k ∈ Finset.range n, m k n
  have hd (n : ℕ) : 1 ≤ D n :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hm k n)
  have hd' (n : ℕ) : 0 < D n := one_pos.trans_le (hd n)
  refine ⟨fun n => (D n)⁻¹, fun n => inv_pos.mpr (hd' n), ?_⟩
  intro js
  obtain ⟨k,rfl⟩ := hW js
  let M := 1 + ∑ i ∈ Finset.range (k+1), m k i
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hm k i)
  refine ⟨M,fun i x => ?_⟩
  rw [map_smul,map_smul,smul_eq_mul,abs_mul,abs_inv,abs_of_pos (hd' i),
    inv_mul_le_iff₀ (hd' i)]
  apply (hp k i x).trans
  rcases lt_or_ge k i with h|h
  · apply le_trans _ (le_mul_of_one_le_right (hd' i).le hM)
    exact (Finset.single_le_sum (f := fun j => m j i) (fun j _ => hm j i)
      (Finset.mem_range.mpr h)).trans (le_add_of_nonneg_left zero_le_one)
  · apply le_trans _ (le_mul_of_one_le_left (zero_le_one.trans hM) (hd i))
    exact (Finset.single_le_sum (f := m k) (fun j _ => hm k j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h))).trans (le_add_of_nonneg_left zero_le_one)

private def wallis (n : ℕ) := avg ((cs 0)^(2*n))

private theorem wallis_step (n : ℕ) :
    (2*(n:ℝ)+2) * wallis (n+1) = (2*(n:ℝ)+1) * wallis n := by
  have e := stokes 0 (sn 0 * (cs 0)^(2*n+1))
  rw [Derivation.leibniz,Derivation.leibniz_pow,d_sn,d_cs,if_pos rfl,if_pos rfl,
    Nat.add_sub_cancel,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_smul_comm,
    map_add,map_nsmul,nsmul_eq_mul] at e
  have h₁ : sn 0 * (cs 0 ^ (2*n) * -sn 0) =
      cs 0 ^ (2*(n+1)) - cs 0 ^ (2*n) := by
    rw [Nat.mul_add,Nat.mul_one,pow_add]
    calc
      _ = -(cs 0 ^ (2*n)) * (sn 0 ^ 2) := by ring
      _ = _ := by rw [eq_sub_of_add_eq (TorusSpace.circle 0)]; ring
  have h₂ : cs 0 ^ (2*n+1) * cs 0 = cs 0 ^ (2*(n+1)) := by ring
  rw [h₁,h₂,map_sub] at e
  push_cast at e
  unfold wallis
  linarith only [e]

#print axioms wallis_step

private theorem wallis_small (n : ℕ) : (n+1 : ℝ) * wallis n ^2 ≤ 1 := by
  induction n with
  | zero => simp [wallis,avg_one]
  | succ n ih =>
    push_cast
    have he := congrArg (fun a : ℝ => a^2) (wallis_step n)
    dsimp only at he
    rw [mul_pow,mul_pow] at he
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show 0 < 2*(n:ℝ)+2 by positivity))
    calc
      _ = ((n:ℝ)+2)*(2*n+1)^2*wallis n^2 := by linear_combination ((n:ℝ)+2)*he
      _ ≤ (2*n+2)^2*((n+1)*wallis n^2) := by
        rw [← mul_assoc (a := (2*(n:ℝ)+2)^2)]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        linarith only [Nat.cast_nonneg (α := ℝ) n]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (sq_nonneg _)

private theorem wallis_nonneg (n : ℕ) : 0 ≤ wallis n := by
  rw [wallis,Nat.mul_comm,pow_mul]; exact avg_sq_nonneg _

/-- Even with all fixed derivatives bounded, no common linear estimate
of the uniform norm in terms of the L² scale follows. -/
theorem endpoint_fails :
    ∃ (A : ℕ → R) (y : ℕ → ℝ), (∀ i, 0 ≤ y i) ∧
      (∀ js : Word, ∃ C : ℝ, ∀ i x, |eval x (Contact.partials js (A i))| ≤ C) ∧
      (∀ i, avg (A i * A i) = y i ^ 2) ∧
      ¬ ∃ C : ℝ, ∀ i x, |eval x (A i)| ≤ C * y i := by
  obtain ⟨a,ha,h⟩ := normalize (fun n => cs 0 ^ n)
  refine ⟨fun n => a n • cs 0 ^ n,fun n => a n * Real.sqrt (wallis n),
    fun n => mul_nonneg (ha n).le (Real.sqrt_nonneg _),h,?_,?_⟩
  · intro i
    rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      mul_pow,Real.sq_sqrt (wallis_nonneg i),wallis,Nat.mul_comm 2 i,pow_mul,pow_two (cs 0 ^ i)]
    ring
  · rintro ⟨C,hC⟩
    obtain ⟨i,hi⟩ := exists_nat_gt (C^4)
    specialize hC i 0
    simp only [map_smul,map_pow,cs_eval,Pi.zero_apply,Real.cos_zero,one_pow,smul_eq_mul,
      mul_one,abs_of_pos (ha i)] at hC
    have h₁ : 1 ≤ C * Real.sqrt (wallis i) := by
      apply le_of_mul_le_mul_left _ (ha i)
      rwa [mul_one,mul_left_comm]
    have h₂ := one_le_pow₀ h₁ (n := 4)
    rw [mul_pow,show Real.sqrt (wallis i)^4 = wallis i^2 by
      rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt (wallis_nonneg i)]] at h₂
    have hl := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (i:ℝ)+1 by positivity)
    have hu := mul_le_mul_of_nonneg_left (wallis_small i) (show 0 ≤ C^4 by positivity)
    linarith only [hi,hl,hu]

#print axioms endpoint_fails

end ADM.Quantum.TorusInterpolation
