import OneTime

/- **Clocks that disturb each other a little.** In reality the clocks change each other's rates, by gravity for example, and a universe with a finite past does not have an exact total energy. The moments of `OneTime` still follow each other by the law of the whole for as long as these disturbances stay small. -/
namespace Roughly
open scoped InnerProductSpace ComplexConjugate
open Accord Instants OneTime ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {M U : V →L[ℂ] V} {Ψ : V}

theorem power_le (hM : ‖M‖ ≤ 1) (l : ℕ) (Φ : V) : ‖(M ^ l) Φ‖ ≤ ‖Φ‖ := by
  induction l with
  | zero => simp
  | succ l ih =>
    have s : (M ^ (l + 1)) Φ = M ((M ^ l) Φ) := by rw [pow_succ']; rfl
    rw [s]
    exact ((M.le_of_opNorm_le hM _).trans_eq (one_mul _)).trans ih

/-- Each step of the hand adds the error of one step. -/
theorem steps (hM : ‖M‖ ≤ 1) (one : ‖Ψ‖ = 1) {u p : ℂ} (hu : ‖u‖ = 1) {ε η : ℝ} (hε : ∀ v, ‖M (U v) - u • U (M v)‖ ≤ ε * ‖v‖) (hη : ‖U Ψ - p • Ψ‖ ≤ η) (l : ℕ) :
    ‖U ((M ^ l) Ψ) - (p * conj u ^ l) • (M ^ l) Ψ‖ ≤ η + l * ε := by
  have uu : conj u * u = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  have ε0 : 0 ≤ ε := by have := (norm_nonneg _).trans (hε Ψ); rwa [one, mul_one] at this
  induction l with
  | zero => simpa using hη
  | succ l ih =>
    have s : (M ^ (l + 1)) Ψ = M ((M ^ l) Ψ) := by rw [pow_succ']; rfl
    set x := (M ^ l) Ψ with hx
    have x1 : ‖x‖ ≤ 1 := (power_le hM l Ψ).trans_eq one
    have a : ‖U (M x) - conj u • M (U x)‖ ≤ ε := by
      have e : U (M x) - conj u • M (U x) = -(conj u • (M (U x) - u • U (M x))) := by
        rw [smul_sub, smul_smul, uu, one_smul]
        abel
      rw [e, norm_neg, norm_smul, RCLike.norm_conj, hu, one_mul]
      exact (hε x).trans (mul_le_of_le_one_right ε0 x1)
    have b : ‖conj u • M (U x) - (p * conj u ^ (l + 1)) • M x‖ ≤ η + l * ε := by
      have e : conj u • M (U x) - (p * conj u ^ (l + 1)) • M x = conj u • M (U x - (p * conj u ^ l) • x) := by
        rw [map_sub, map_smul, smul_sub, smul_smul]
        congr 2
        ring
      rw [e, norm_smul, RCLike.norm_conj, hu, one_mul]
      exact ((M.le_of_opNorm_le hM _).trans_eq (one_mul _)).trans ih
    rw [s]
    calc _ ≤ ‖U (M x) - conj u • M (U x)‖ + ‖conj u • M (U x) - (p * conj u ^ (l + 1)) • M x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε + (η + l * ε) := add_le_add a b
      _ = _ := by push_cast; ring

variable [CompleteSpace V]

/-- The states of the steps stay long. -/
theorem lasting (one : ‖Ψ‖ = 1) {κ : ℝ} (hκ : 0 ≤ κ) (h : ∀ Φ, ‖adjoint M Φ‖ ^ 2 ≤ ‖M Φ‖ ^ 2 + κ * ‖Φ‖ ^ 2) {K : ℕ} (hK : (K - 1 : ℝ) * κ < ‖M Ψ‖ ^ 2) {l : ℕ} (hl : l < K) :
    (‖M Ψ‖ ^ 2 - (K - 1) * κ) ^ l ≤ ‖(M ^ l) Ψ‖ ^ 2 := by
  induction l with
  | zero => simp [one]
  | succ l ih =>
    have k := keeps one hκ h l
    have : (l : ℝ) * κ ≤ (K - 1) * κ := by
      gcongr
      have : ((l + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hl.le
      push_cast at this
      linarith
    have b0 : 0 ≤ ‖M Ψ‖ ^ 2 - (K - 1) * κ := by linarith
    calc _ = (‖M Ψ‖ ^ 2 - (K - 1) * κ) * (‖M Ψ‖ ^ 2 - (K - 1) * κ) ^ l := by rw [pow_succ']
      _ ≤ (‖M Ψ‖ ^ 2 - (K - 1) * κ) * ‖(M ^ l) Ψ‖ ^ 2 := by gcongr; exact ih (by omega)
      _ ≤ (‖M Ψ‖ ^ 2 - l * κ) * ‖(M ^ l) Ψ‖ ^ 2 := by gcongr
      _ ≤ _ := k

/-- **The moments follow each other as long as the disturbances are small.** A movement `U` of the whole changes the state by at most `η`, up to a phase, and it turns the hand by `u` up to an error `ε`. Then it takes the moment `z` to the moment `u z`, with an error that is a fixed number times `η + K ε`. -/
theorem follows (hM : ‖M‖ ≤ 1) (one : ‖Ψ‖ = 1) {u p : ℂ} (hu : ‖u‖ = 1) {ε η : ℝ} (hε : ∀ v, ‖M (U v) - u • U (M v)‖ ≤ ε * ‖v‖) (hη : ‖U Ψ - p • Ψ‖ ≤ η)
    {κ : ℝ} (hκ : 0 ≤ κ) (h : ∀ Φ, ‖adjoint M Φ‖ ^ 2 ≤ ‖M Φ‖ ^ 2 + κ * ‖Φ‖ ^ 2) {K : ℕ} (hc : (K - 1 : ℝ) * κ < ‖M Ψ‖ ^ 2) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖U (instant M Ψ K z) - p • instant M Ψ K (u * z)‖ ≤ √K * (η + K * ε) / √((‖M Ψ‖ ^ 2 - (K - 1) * κ) ^ K) := by
  set b := ‖M Ψ‖ ^ 2 - (K - 1) * κ with hb
  have ε0 : 0 ≤ ε := by have := (norm_nonneg _).trans (hε Ψ); rwa [one, mul_one] at this
  have η0 : 0 ≤ η := (norm_nonneg _).trans hη
  rcases Nat.eq_zero_or_pos K with k0 | k0
  · subst k0; simp [instant]
  have b0 : 0 < b := by linarith
  have b1 : b ≤ 1 := by
    have : ‖M Ψ‖ ≤ 1 := ((M.le_of_opNorm_le hM _).trans_eq (one_mul _)).trans_eq one
    have : ‖M Ψ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) this
    have k1 : (1 : ℝ) ≤ K := by exact_mod_cast k0
    have : (0 : ℝ) ≤ (K - 1) * κ := mul_nonneg (by linarith) hκ
    linarith
  have B : 0 < √(b ^ K) := Real.sqrt_pos.mpr (pow_pos b0 K)
  have e : U (instant M Ψ K z) - p • instant M Ψ K (u * z) = (((√K)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range K, (conj z ^ l * ((‖(M ^ l) Ψ‖⁻¹ : ℝ) : ℂ)) • (U ((M ^ l) Ψ) - (p * conj u ^ l) • (M ^ l) Ψ) := by
    rw [instant, instant, map_smul, map_sum, smul_comm p, ← smul_sub, Finset.smul_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [rung, map_smul, smul_sub, smul_smul, map_mul, mul_pow]
    congr 2
    ring
  have t : ∀ l ∈ Finset.range K, ‖(conj z ^ l * ((‖(M ^ l) Ψ‖⁻¹ : ℝ) : ℂ)) • (U ((M ^ l) Ψ) - (p * conj u ^ l) • (M ^ l) Ψ)‖ ≤ (η + K * ε) / √(b ^ K) := fun l hl => by
    have hl' := Finset.mem_range.mp hl
    have n : √(b ^ K) ≤ ‖(M ^ l) Ψ‖ := by
      rw [Real.sqrt_le_left (norm_nonneg _)]
      exact (pow_le_pow_of_le_one b0.le b1 hl'.le).trans (lasting one hκ h hc hl')
    rw [norm_smul, norm_mul, norm_pow, RCLike.norm_conj, hz, one_pow, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
    have s := steps hM one hu hε hη l
    have : (l : ℝ) ≤ K := by exact_mod_cast hl'.le
    gcongr
    exact s.trans (by gcongr)
  rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have K0 : (0 : ℝ) < K := by exact_mod_cast k0
  calc _ ≤ (√K)⁻¹ * ∑ _l ∈ Finset.range K, (η + K * ε) / √(b ^ K) := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum t)
    _ = ((√K)⁻¹ * K) * ((η + K * ε) / √(b ^ K)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ = √K * ((η + K * ε) / √(b ^ K)) := by
        congr 1
        rw [inv_mul_eq_div, Real.div_sqrt]
    _ = _ := by ring

#print axioms power_le
#print axioms steps
#print axioms lasting
#print axioms follows
end Roughly

#print axioms Roughly.steps
#print axioms Roughly.lasting
#print axioms Roughly.follows
