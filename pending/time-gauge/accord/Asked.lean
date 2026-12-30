import OneTime

/- **Asking some of the clocks what time it is.** One observer asks a group of clocks, and another looks at a different group. The question has the `K` marks of the dial as answers, or no answer. It is a measurement on the first group only. After each answer the second group points at the mark that the first group has given. -/
namespace Asked
open scoped InnerProductSpace ComplexConjugate
open Accord Instants OneTime

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- What the answer `z` does to the state. The answer comes from the operator `K⁻¹ • ask A K z`. -/
noncomputable def ask (A : V →L[ℂ] V) (K : ℕ) (z : ℂ) : V →L[ℂ] V := ∑ l ∈ Finset.range K, conj z ^ l • A ^ l

theorem ask_apply (A : V →L[ℂ] V) (K : ℕ) (z : ℂ) (Φ : V) : ask A K z Φ = ∑ l ∈ Finset.range K, conj z ^ l • (A ^ l) Φ := by
  simp [ask, ContinuousLinearMap.sum_apply]

theorem power_le {A : V →L[ℂ] V} (hA : ‖A‖ ≤ 1) (l : ℕ) (Φ : V) : ‖(A ^ l) Φ‖ ≤ ‖Φ‖ := by
  induction l with
  | zero => simp
  | succ l ih =>
    have s : (A ^ (l + 1)) Φ = A ((A ^ l) Φ) := by rw [pow_succ']; rfl
    rw [s]
    exact ((A.le_of_opNorm_le hA _).trans_eq (one_mul _)).trans ih

/-- **It is a measurement.** The probabilities of the `K` answers add up to at most one, in every state. What is missing is the probability of no answer. -/
theorem legal {A : V →L[ℂ] V} (hA : ‖A‖ ≤ 1) {K : ℕ} (hK : K ≠ 0) (Φ : V) : ∑ k : Fin K, ‖(K : ℂ)⁻¹ • ask A K (mark K ^ (k : ℕ)) Φ‖ ^ 2 ≤ ‖Φ‖ ^ 2 := by
  have k0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have c0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK
  have r : (((√K)⁻¹ : ℝ) : ℂ) * (((√K)⁻¹ : ℝ) : ℂ) = (K : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg K)]
    push_cast
    rfl
  have w : ∀ k j : Fin K, ∑ l : Fin K, conj ((((√K)⁻¹ : ℝ) : ℂ) * conj (mark K ^ (k : ℕ)) ^ (l : ℕ)) * ((((√K)⁻¹ : ℝ) : ℂ) * conj (mark K ^ (j : ℕ)) ^ (l : ℕ)) = if k = j then 1 else 0 := fun k j => by
    have : ∀ l : Fin K, conj ((((√K)⁻¹ : ℝ) : ℂ) * conj (mark K ^ (k : ℕ)) ^ (l : ℕ)) * ((((√K)⁻¹ : ℝ) : ℂ) * conj (mark K ^ (j : ℕ)) ^ (l : ℕ)) = (K : ℂ)⁻¹ * (mark K ^ (k : ℕ) * conj (mark K ^ (j : ℕ))) ^ (l : ℕ) := fun l => by
      rw [map_mul, Complex.conj_ofReal, map_pow, Complex.conj_conj, mul_pow, ← r]
      ring
    rw [Finset.sum_congr rfl fun l _ => this l, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun l => (mark K ^ (k : ℕ) * conj (mark K ^ (j : ℕ))) ^ l)]
    split_ifs with e
    · rw [e, mark_conj]
      simp [c0]
    · rw [around, mul_zero]
      · intro h
        apply e
        apply Fin.ext
        refine (mark_prim hK).pow_inj k.2 j.2 ?_
        have m := mark_conj K j
        calc mark K ^ (k : ℕ) = mark K ^ (k : ℕ) * (mark K ^ (j : ℕ) * conj (mark K ^ (j : ℕ))) := by rw [m, mul_one]
          _ = (mark K ^ (k : ℕ) * conj (mark K ^ (j : ℕ))) * mark K ^ (j : ℕ) := by ring
          _ = mark K ^ (j : ℕ) := by rw [h, one_mul]
      · have p : mark K ^ K = 1 := (mark_prim hK).pow_eq_one
        rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm _ K, mul_comm _ K, pow_mul, pow_mul, p]
        simp
  have b := bessel (fun (k l : Fin K) => (((√K)⁻¹ : ℝ) : ℂ) * conj (mark K ^ (k : ℕ)) ^ (l : ℕ)) w (fun l => (A ^ (l : ℕ)) Φ)
  have e : ∀ k : Fin K, ‖(K : ℂ)⁻¹ • ask A K (mark K ^ (k : ℕ)) Φ‖ ^ 2 = (K : ℝ)⁻¹ * ‖∑ l : Fin K, ((((√K)⁻¹ : ℝ) : ℂ) * conj (mark K ^ (k : ℕ)) ^ (l : ℕ)) • (A ^ (l : ℕ)) Φ‖ ^ 2 := fun k => by
    simp only [mul_smul]
    rw [← Finset.smul_sum, Fin.sum_univ_eq_sum_range (fun l => conj (mark K ^ (k : ℕ)) ^ l • (A ^ l) Φ), ← ask_apply, norm_smul, norm_smul, mul_pow, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt (Nat.cast_nonneg K), norm_inv, Complex.norm_natCast, inv_pow]
    field_simp
  rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.mul_sum]
  calc (K : ℝ)⁻¹ * _ ≤ (K : ℝ)⁻¹ * ∑ l : Fin K, ‖(A ^ (l : ℕ)) Φ‖ ^ 2 := by gcongr
    _ ≤ (K : ℝ)⁻¹ * ∑ _l : Fin K, ‖Φ‖ ^ 2 := by
        gcongr with l
        exact power_le hA l Φ
    _ = ‖Φ‖ ^ 2 := by simp [k0.ne']

/-- The number that the chance of an answer is made of. -/
noncomputable def yield (A : V →L[ℂ] V) (Ψ : V) (K : ℕ) : ℝ := ∑ l ∈ Finset.range K, ‖(A ^ l) Ψ‖ ^ 2

theorem yield_ge {A : V →L[ℂ] V} {Ψ : V} (hΨ : ‖Ψ‖ = 1) {K : ℕ} (hK : K ≠ 0) : 1 ≤ yield A Ψ K := by
  have := Finset.single_le_sum (f := fun l => ‖(A ^ l) Ψ‖ ^ 2) (fun l _ => by positivity) (Finset.mem_range.mpr (Nat.pos_of_ne_zero hK))
  simpa [hΨ] using this

/-- **No answer is special.** All `K` answers have the same probability. -/
theorem even {A : V →L[ℂ] V} {Ψ : V} (ht : Turns A Ψ) (K : ℕ) {z : ℂ} (hz : ‖z‖ = 1) : ‖ask A K z Ψ‖ ^ 2 = yield A Ψ K := by
  have zz : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  rw [← @inner_self_eq_norm_sq ℂ, ask_apply, sum_inner, map_sum, yield]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [inner_sum, Finset.sum_eq_single l]
  · rw [inner_smul_left, inner_smul_right, map_pow, Complex.conj_conj, ← mul_assoc, ← mul_pow, zz, one_pow, one_mul]
    exact inner_self_eq_norm_sq _
  · intro k _ hk
    rw [inner_smul_left, inner_smul_right, ht l k hk.symm, mul_zero, mul_zero]
  · exact fun h => absurd hl h

/-- After the answer `z` the asked clocks point at `z`. -/
theorem own {A : V →L[ℂ] V} {Ψ : V} (hΨ : ‖Ψ‖ = 1) (ht : Turns A Ψ) {K : ℕ} (hK : K ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) : ⟪ask A K z Ψ, A (ask A K z Ψ)⟫_ℂ = ((yield A Ψ K - 1 : ℝ) : ℂ) * z := by
  have zz : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have s : ∀ l, A ((A ^ l) Ψ) = (A ^ (l + 1)) Ψ := fun l => by rw [pow_succ']; rfl
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
  have y : yield A Ψ n.succ - 1 = ∑ l ∈ Finset.range n, ‖(A ^ (l + 1)) Ψ‖ ^ 2 := by
    rw [yield, Finset.sum_range_succ']
    simp [hΨ]
  rw [y, ask_apply, map_sum, inner_sum, Finset.sum_range_succ]
  have t : ∀ l ∈ Finset.range n, ⟪∑ k ∈ Finset.range n.succ, conj z ^ k • (A ^ k) Ψ, A (conj z ^ l • (A ^ l) Ψ)⟫_ℂ = ((‖(A ^ (l + 1)) Ψ‖ ^ 2 : ℝ) : ℂ) * z := fun l hl => by
    have hl' : l + 1 ∈ Finset.range n.succ := by simpa using hl
    rw [map_smul, s, sum_inner, Finset.sum_eq_single (l + 1)]
    · rw [inner_smul_left, inner_smul_right, map_pow, Complex.conj_conj, inner_self_eq_norm_sq_to_K]
      push_cast
      calc z ^ (l + 1) * (conj z ^ l * (‖(A ^ (l + 1)) Ψ‖ : ℂ) ^ 2) = (z * conj z) ^ l * (‖(A ^ (l + 1)) Ψ‖ : ℂ) ^ 2 * z := by ring
        _ = _ := by rw [zz, one_pow, one_mul]
    · intro k _ hk
      rw [inner_smul_left, inner_smul_right, ht k (l + 1) hk, mul_zero, mul_zero]
    · exact fun k => absurd hl' k
  have last : ⟪∑ k ∈ Finset.range n.succ, conj z ^ k • (A ^ k) Ψ, A (conj z ^ n • (A ^ n) Ψ)⟫_ℂ = 0 := by
    rw [map_smul, s, sum_inner]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [inner_smul_left, inner_smul_right, ht k (n + 1) (Finset.mem_range.mp hk).ne, mul_zero, mul_zero]
  rw [last, add_zero, Finset.sum_congr rfl t, ← Finset.sum_mul, Complex.ofReal_sum]

/-- **The other clocks show the answer.** Let the hand `B` belong to other things than `A`, and let `B` agree with `A` up to `δ`. After the answer `z` the average of `B` is `z` times `1 - 1 / yield`, up to `K δ`. -/
theorem told {A B : V →L[ℂ] V} {Ψ : V} (hΨ : ‖Ψ‖ = 1) (hA : ‖A‖ ≤ 1) (ht : Turns A Ψ) (hAB : ∀ v, A (B v) = B (A v)) {K : ℕ} (hK : K ≠ 0) {δ : ℝ} (hδ : ‖A Ψ - B Ψ‖ ≤ δ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖((yield A Ψ K)⁻¹ : ℝ) * ⟪ask A K z Ψ, B (ask A K z Ψ)⟫_ℂ - ((1 - 1 / yield A Ψ K : ℝ) : ℂ) * z‖ ≤ K * δ := by
  set Q := yield A Ψ K with hQ
  have Q1 : 1 ≤ Q := yield_ge hΨ hK
  have Q0 : 0 < Q := by linarith
  have com : ∀ l v, (A ^ l) (B v) = B ((A ^ l) v) := fun l v => by
    induction l with
    | zero => rfl
    | succ l ih => rw [pow_succ', ContinuousLinearMap.mul_apply, ih, hAB]; rfl
  have com' : ∀ l v, (A ^ l) (A v) = A ((A ^ l) v) := fun l v => by
    have h : A ^ l * A = A * A ^ l := by rw [← pow_succ, pow_succ']
    exact congrArg (fun T : V →L[ℂ] V => T v) h
  have d : A (ask A K z Ψ) - B (ask A K z Ψ) = ask A K z (A Ψ - B Ψ) := by
    simp only [ask_apply, map_sum, map_smul, ← Finset.sum_sub_distrib, map_sub, com, com']
  have dn : ‖A (ask A K z Ψ) - B (ask A K z Ψ)‖ ≤ K * δ := by
    rw [d, ask_apply]
    calc _ ≤ ∑ l ∈ Finset.range K, ‖conj z ^ l • (A ^ l) (A Ψ - B Ψ)‖ := norm_sum_le _ _
      _ ≤ ∑ _l ∈ Finset.range K, δ := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [norm_smul, norm_pow, RCLike.norm_conj, hz, one_pow, one_mul]
          exact (power_le hA l _).trans hδ
      _ = K * δ := by simp
  have n : ‖ask A K z Ψ‖ = √Q := by rw [hQ, ← even ht K hz, Real.sqrt_sq (norm_nonneg _)]
  have o := own hΨ ht hK hz
  have e : ((Q⁻¹ : ℝ) : ℂ) * ⟪ask A K z Ψ, B (ask A K z Ψ)⟫_ℂ - ((1 - 1 / Q : ℝ) : ℂ) * z = -(((Q⁻¹ : ℝ) : ℂ) * ⟪ask A K z Ψ, A (ask A K z Ψ) - B (ask A K z Ψ)⟫_ℂ) := by
    have q : (Q : ℂ) ≠ 0 := by exact_mod_cast Q0.ne'
    rw [inner_sub_right, o]
    push_cast
    field_simp
    ring
  rw [e, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  calc Q⁻¹ * ‖⟪ask A K z Ψ, A (ask A K z Ψ) - B (ask A K z Ψ)⟫_ℂ‖ ≤ Q⁻¹ * (√Q * (K * δ)) := by
        gcongr
        exact (norm_inner_le_norm _ _).trans (by rw [n]; gcongr)
    _ = (√Q)⁻¹ * (K * δ) := by
        have : Q = √Q * √Q := (Real.mul_self_sqrt Q0.le).symm
        have q : √Q ≠ 0 := (Real.sqrt_pos.mpr Q0).ne'
        conv_lhs => rw [this]
        rw [Real.sqrt_mul_self (Real.sqrt_nonneg _)]
        field_simp
    _ ≤ 1 * (K * δ) := by
        gcongr
        exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr Q1)
    _ = K * δ := one_mul _

#print axioms ask_apply
#print axioms power_le
#print axioms legal
#print axioms yield_ge
#print axioms even
#print axioms own
#print axioms told
end Asked

#print axioms Asked.legal
#print axioms Asked.even
#print axioms Asked.own
#print axioms Asked.told
