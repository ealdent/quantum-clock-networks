import Mathlib.Analysis.InnerProductSpace.Adjoint

/- **When many clocks show a time at all.** No time and no law of change is used on this page. There are clocks, each with a hand, and one state of the whole. The hand of a clock is an operator of size at most one, as the number `exp(iθ)` for a hand at the angle `θ`. The question is whether there is anything that the clocks show. The answer depends on the pairs of clocks only. -/
namespace Accord
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]

/-- The average of the hands of all clocks. -/
noncomputable def mean (a : ι → V →L[ℂ] V) : V →L[ℂ] V := (Fintype.card ι : ℂ)⁻¹ • ∑ i, a i

/-- How well the clocks agree with each other in pairs, on average over all pairs. -/
noncomputable def accord (a : ι → V →L[ℂ] V) (Ψ : V) : ℝ := (∑ i, ∑ j, (⟪a i Ψ, a j Ψ⟫_ℂ).re) / (Fintype.card ι : ℝ) ^ 2

/-- How well the clocks agree, on average, with a thing `X` that takes the state to `x = X Ψ`. -/
noncomputable def shown (a : ι → V →L[ℂ] V) (Ψ x : V) : ℂ := (Fintype.card ι : ℂ)⁻¹ * ∑ i, ⟪x, a i Ψ⟫_ℂ

theorem mean_apply (a : ι → V →L[ℂ] V) (Ψ : V) : mean a Ψ = (Fintype.card ι : ℂ)⁻¹ • ∑ i, a i Ψ := by
  simp [mean]

theorem shown_eq (a : ι → V →L[ℂ] V) (Ψ x : V) : shown a Ψ x = ⟪x, mean a Ψ⟫_ℂ := by
  rw [mean_apply, inner_smul_right, inner_sum, shown]

/-- The size of the average hand is the agreement of the pairs. -/
theorem mean_sq (a : ι → V →L[ℂ] V) (Ψ : V) : ‖mean a Ψ‖ ^ 2 = accord a Ψ := by
  have h : ‖∑ i, a i Ψ‖ ^ 2 = ∑ i, ∑ j, (⟪a i Ψ, a j Ψ⟫_ℂ).re := by
    rw [← @inner_self_eq_norm_sq ℂ, sum_inner]
    simp only [inner_sum]
    simp
  rw [mean_apply, norm_smul, mul_pow, h, accord, norm_inv, Complex.norm_natCast, inv_pow, div_eq_inv_mul]

theorem accord_nonneg (a : ι → V →L[ℂ] V) (Ψ : V) : 0 ≤ accord a Ψ := by
  rw [← mean_sq]
  positivity

/-- The average hand has size at most one. -/
theorem mean_le (a : ι → V →L[ℂ] V) (ha : ∀ i, ‖a i‖ ≤ 1) : ‖mean a‖ ≤ 1 := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [mean]
  have p : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  calc ‖mean a‖ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖a i‖ := by
        rw [mean, norm_smul, norm_inv, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, 1 := by gcongr with i; exact ha i
    _ = 1 := by simp [p.ne']

theorem accord_le (a : ι → V →L[ℂ] V) (ha : ∀ i, ‖a i‖ ≤ 1) {Ψ : V} (hΨ : ‖Ψ‖ = 1) : accord a Ψ ≤ 1 := by
  rw [← mean_sq]
  have := (mean a).le_of_opNorm_le (mean_le a ha) Ψ
  rw [hΨ, mul_one] at this
  exact pow_le_one₀ (norm_nonneg _) this

/-- **Nothing can agree with the clocks better than they agree with each other.** This holds for every thing, inside the universe or outside it. -/
theorem best (a : ι → V →L[ℂ] V) (Ψ x : V) : ‖shown a Ψ x‖ ≤ ‖x‖ * √(accord a Ψ) := by
  rw [shown_eq, ← mean_sq, Real.sqrt_sq (norm_nonneg _)]
  exact norm_inner_le_norm _ _

/-- The average hand reaches this bound. -/
theorem reached (a : ι → V →L[ℂ] V) (Ψ : V) : shown a Ψ (mean a Ψ) = ((‖mean a Ψ‖ * √(accord a Ψ) : ℝ) : ℂ) := by
  rw [shown_eq, ← mean_sq, Real.sqrt_sq (norm_nonneg _), inner_self_eq_norm_sq_to_K]
  push_cast
  exact pow_two _

/-- **If there is anything that the clocks agree with, then they agree with each other.** So a time that many clocks show is never something in addition to the clocks. -/
theorem needed (a : ι → V →L[ℂ] V) (Ψ : V) {x : V} (hx : ‖x‖ ≤ 1) {s : ℝ} (hs : 0 ≤ s) (h : s ≤ ‖shown a Ψ x‖) : s ^ 2 ≤ accord a Ψ := by
  have h1 : s ≤ √(accord a Ψ) := h.trans ((best a Ψ x).trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hx))
  calc s ^ 2 ≤ √(accord a Ψ) ^ 2 := by gcongr
    _ = accord a Ψ := Real.sq_sqrt (accord_nonneg a Ψ)

/-- **There is only one such thing.** Whatever agrees with the clocks almost as well as possible does almost the same to the state as the average hand. -/
theorem only (a : ι → V →L[ℂ] V) (Ψ : V) (hc : 0 < accord a Ψ) {x : V} (hx : ‖x‖ ≤ 1) {ε : ℝ} (h : √(accord a Ψ) * (1 - ε) ≤ (shown a Ψ x).re) :
    ‖x - ((√(accord a Ψ))⁻¹ : ℝ) • mean a Ψ‖ ^ 2 ≤ 2 * ε := by
  have hs : 0 < √(accord a Ψ) := Real.sqrt_pos.mpr hc
  have hm : ‖mean a Ψ‖ = √(accord a Ψ) := by rw [← mean_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [shown_eq] at h
  have e := @norm_sub_sq ℂ V _ _ _ x (((√(accord a Ψ))⁻¹ : ℝ) • mean a Ψ)
  have n : ‖((√(accord a Ψ))⁻¹ : ℝ) • mean a Ψ‖ = 1 := by
    rw [norm_smul, hm, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hs.ne']
  have i : RCLike.re ⟪x, ((√(accord a Ψ))⁻¹ : ℝ) • mean a Ψ⟫_ℂ = (√(accord a Ψ))⁻¹ * (⟪x, mean a Ψ⟫_ℂ).re := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
    simp
  rw [i, n] at e
  have k : 1 - ε ≤ (√(accord a Ψ))⁻¹ * (⟪x, mean a Ψ⟫_ℂ).re := by
    rw [inv_mul_eq_div, le_div_iff₀ hs, mul_comm]
    exact h
  have u : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
  rw [e]
  nlinarith [u, k]

/-- Two things that both agree with the clocks almost as well as possible are almost the same. -/
theorem same (a : ι → V →L[ℂ] V) (Ψ : V) (hc : 0 < accord a Ψ) {x y : V} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) {ε : ℝ}
    (h : √(accord a Ψ) * (1 - ε) ≤ (shown a Ψ x).re) (k : √(accord a Ψ) * (1 - ε) ≤ (shown a Ψ y).re) : ‖x - y‖ ≤ 2 * √(2 * ε) := by
  have p := Real.le_sqrt_of_sq_le (only a Ψ hc hx h)
  have q := Real.le_sqrt_of_sq_le (only a Ψ hc hy k)
  have := norm_sub_le_norm_sub_add_norm_sub x (((√(accord a Ψ))⁻¹ : ℝ) • mean a Ψ) y
  rw [norm_sub_rev (((√(accord a Ψ))⁻¹ : ℝ) • mean a Ψ) y] at this
  linarith

section several
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Sums with orthonormal weights are together not longer than what is summed. -/
theorem bessel (w : κ → ι → ℂ) (hw : ∀ k l, ∑ i, conj (w k i) * w l i = if k = l then 1 else 0) (x : ι → V) :
    ∑ k, ‖∑ i, w k i • x i‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 := by
  set y : κ → V := fun k => ∑ i, w k i • x i with hy
  have h1 : ∑ i, ⟪x i, ∑ k, conj (w k i) • y k⟫_ℂ = ∑ k, ⟪y k, y k⟫_ℂ := by
    simp only [inner_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_rhs => rw [hy]
    simp only [sum_inner, inner_smul_left, inner_smul_right]
    rfl
  have h2 : ∑ i, ⟪∑ k, conj (w k i) • y k, ∑ k, conj (w k i) • y k⟫_ℂ = ∑ k, ⟪y k, y k⟫_ℂ := by
    simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, Complex.conj_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ l, ∑ i, conj (w k i) * (w l i * ⟪y l, y k⟫_ℂ) = (if k = l then 1 else 0) * ⟪y l, y k⟫_ℂ := fun l => by
      rw [← hw k l, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp [this]
  have h3 : ∀ i, ‖x i - ∑ k, conj (w k i) • y k‖ ^ 2 = ‖x i‖ ^ 2 - 2 * (⟪x i, ∑ k, conj (w k i) • y k⟫_ℂ).re + (⟪∑ k, conj (w k i) • y k, ∑ k, conj (w k i) • y k⟫_ℂ).re := fun i => by
    rw [@norm_sub_sq ℂ, ← @inner_self_eq_norm_sq ℂ V _ _ _ (∑ k, conj (w k i) • y k)]
    rfl
  have h4 : 0 ≤ ∑ i, ‖x i - ∑ k, conj (w k i) • y k‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have h5 : ∑ k, (⟪y k, y k⟫_ℂ).re = ∑ k, ‖y k‖ ^ 2 := Finset.sum_congr rfl fun k _ => @inner_self_eq_norm_sq ℂ V _ _ _ (y k)
  simp only [h3, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.re_sum, h1, h2] at h4
  rw [Complex.re_sum, h5] at h4
  linarith

/-- **The number of different times is limited.** A time is here a set of weights `w k`, which say how much each clock takes part in it. Different times have orthogonal weights. If each of them is shown with a strength of at least `ε`, then there are at most `1 / ε` of them, however many clocks there are. -/
theorem few (a : ι → V →L[ℂ] V) (ha : ∀ i, ‖a i‖ ≤ 1) {Ψ : V} (hΨ : ‖Ψ‖ = 1) (w : κ → ι → ℂ) (hw : ∀ k l, ∑ i, conj (w k i) * w l i = if k = l then 1 else 0)
    {ε : ℝ} (h : ∀ k, ε * Fintype.card ι ≤ ‖∑ i, w k i • a i Ψ‖ ^ 2) (hι : 0 < Fintype.card ι) : Fintype.card κ * ε ≤ 1 := by
  have p : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hι
  have h1 : Fintype.card κ * (ε * Fintype.card ι) ≤ ∑ k, ‖∑ i, w k i • a i Ψ‖ ^ 2 := by
    have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h k
    simpa using this
  have h2 : ∑ i, ‖a i Ψ‖ ^ 2 ≤ Fintype.card ι := by
    have : ∀ i ∈ Finset.univ, ‖a i Ψ‖ ^ 2 ≤ 1 := fun i _ => by
      have := (a i).le_of_opNorm_le (ha i) Ψ
      rw [hΨ, mul_one] at this
      exact pow_le_one₀ (norm_nonneg _) this
    simpa using Finset.sum_le_sum this
  have h3 := (h1.trans (bessel w hw fun i => a i Ψ)).trans h2
  rw [← mul_assoc] at h3
  exact le_of_mul_le_mul_right (by linarith) p
end several

section observers
omit [Fintype ι]

/-- The average hand of some of the clocks. -/
noncomputable def group (a : ι → V →L[ℂ] V) (A : Finset ι) : V →L[ℂ] V := (A.card : ℂ)⁻¹ • ∑ i ∈ A, a i

theorem group_inner (a : ι → V →L[ℂ] V) (Ψ : V) (A B : Finset ι) :
    ⟪group a A Ψ, group a B Ψ⟫_ℂ = (A.card : ℂ)⁻¹ * (B.card : ℂ)⁻¹ * ∑ i ∈ A, ∑ j ∈ B, ⟪a i Ψ, a j Ψ⟫_ℂ := by
  simp only [group, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum, map_inv₀, Complex.conj_natCast]
  rw [Finset.sum_comm, ← Finset.mul_sum]
  ring

/-- **Two observers read the same time.** Each looks at his own `m` clocks, and all pairs of different clocks agree equally well. Then what the two groups show differs by at most `√(2 / m)`. -/
theorem observers (a : ι → V →L[ℂ] V) (ha : ∀ i, ‖a i‖ ≤ 1) {Ψ : V} (hΨ : ‖Ψ‖ = 1) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i j, i ≠ j → ⟪a i Ψ, a j Ψ⟫_ℂ = c)
    {A B : Finset ι} (hAB : Disjoint A B) {m : ℕ} (hm : 0 < m) (hA : A.card = m) (hB : B.card = m) : ‖group a A Ψ - group a B Ψ‖ ^ 2 ≤ 2 / m := by
  have p : (0 : ℝ) < m := by exact_mod_cast hm
  have q : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  classical
  have cross : (⟪group a A Ψ, group a B Ψ⟫_ℂ).re = c := by
    rw [group_inner, Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => h i j fun e => Finset.disjoint_left.mp hAB hi (e ▸ hj)]
    simp only [Finset.sum_const, hA, hB, nsmul_eq_mul]
    rw [show (m : ℂ)⁻¹ * (m : ℂ)⁻¹ * (m * (m * (c : ℂ))) = c by field_simp]
    exact Complex.ofReal_re c
  have own : ∀ C : Finset ι, C.card = m → ‖group a C Ψ‖ ^ 2 ≤ c + 1 / m := fun C hC => by
    have e : ‖group a C Ψ‖ ^ 2 = (⟪group a C Ψ, group a C Ψ⟫_ℂ).re := (@inner_self_eq_norm_sq ℂ V _ _ _ _).symm
    have s : (∑ i ∈ C, ∑ j ∈ C, ⟪a i Ψ, a j Ψ⟫_ℂ).re ≤ m * (m * c + 1) := by
      rw [Complex.re_sum]
      have : ∀ i ∈ C, (∑ j ∈ C, ⟪a i Ψ, a j Ψ⟫_ℂ).re ≤ m * c + 1 := fun i hi => by
        rw [Complex.re_sum, ← Finset.add_sum_erase C _ hi, Finset.sum_congr rfl fun j hj => by rw [h i j (Finset.ne_of_mem_erase hj).symm, Complex.ofReal_re]]
        have k : (⟪a i Ψ, a i Ψ⟫_ℂ).re ≤ 1 := by
          have e : (⟪a i Ψ, a i Ψ⟫_ℂ).re = ‖a i Ψ‖ ^ 2 := @inner_self_eq_norm_sq ℂ V _ _ _ _
          have := (a i).le_of_opNorm_le (ha i) Ψ
          rw [hΨ, mul_one] at this
          rw [e]
          exact pow_le_one₀ (norm_nonneg _) this
        rw [Finset.sum_const, nsmul_eq_mul]
        have : ((C.erase i).card : ℝ) ≤ m := by exact_mod_cast hC ▸ Finset.card_erase_le
        nlinarith
      have t := Finset.sum_le_sum this
      rwa [Finset.sum_const, hC, nsmul_eq_mul] at t
    rw [e, group_inner, hC, show (m : ℂ)⁻¹ * (m : ℂ)⁻¹ = (((m : ℝ)⁻¹ * (m : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
    calc (m : ℝ)⁻¹ * (m : ℝ)⁻¹ * _ ≤ (m : ℝ)⁻¹ * (m : ℝ)⁻¹ * (m * (m * c + 1)) := by gcongr
      _ = c + 1 / m := by field_simp
  have e := @norm_sub_sq ℂ V _ _ _ (group a A Ψ) (group a B Ψ)
  have : RCLike.re ⟪group a A Ψ, group a B Ψ⟫_ℂ = c := cross
  rw [e, this]
  have hA' := own A hA
  have hB' := own B hB
  have : (2 : ℝ) / m = 1 / m + 1 / m := by ring
  linarith
end observers

section gentle
/-- **Reading the average hand hardly disturbs a clock.** If `B` belongs to clock `k`, the order in which `B` and the average hand act matters by at most `2 / N`. -/
theorem quiet (a : ι → V →L[ℂ] V) (ha : ∀ i, ‖a i‖ ≤ 1) (B : V →L[ℂ] V) (k : ι) (hB : ∀ i, i ≠ k → a i * B = B * a i) : ‖mean a * B - B * mean a‖ ≤ 2 * ‖B‖ / Fintype.card ι := by
  have e : mean a * B - B * mean a = (Fintype.card ι : ℂ)⁻¹ • (a k * B - B * a k) := by
    classical
    rw [mean, smul_mul_assoc, mul_smul_comm, ← smul_sub, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single k (fun i _ hi => by rw [hB i hi, sub_self]) (fun h => absurd (Finset.mem_univ k) h)]
  rw [e, norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  gcongr
  calc ‖a k * B - B * a k‖ ≤ ‖a k‖ * ‖B‖ + ‖B‖ * ‖a k‖ := (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ 1 * ‖B‖ + ‖B‖ * 1 := by gcongr <;> exact ha k
    _ = 2 * ‖B‖ := by ring

variable [CompleteSpace V]
open ContinuousLinearMap

/-- Different clocks: the hand of one and the opposite hand of another can be used in any order. -/
def Separate (a : ι → V →L[ℂ] V) : Prop := ∀ i j, i ≠ j → a i * adjoint (a j) = adjoint (a j) * a i

/-- **The average hand is almost an ordinary number.** Turning it forward or backward first makes a difference of at most the sum of the squares of the weights. For equal weights this is `1 / N`. -/
theorem calm (a : ι → V →L[ℂ] V) (ha : ∀ i, ‖a i‖ ≤ 1) (hs : Separate a) (v : ι → ℂ) (Φ : V) :
    ‖adjoint (∑ i, v i • a i) Φ‖ ^ 2 ≤ ‖(∑ i, v i • a i) Φ‖ ^ 2 + (∑ i, ‖v i‖ ^ 2) * ‖Φ‖ ^ 2 := by
  have l : ‖adjoint (∑ i, v i • a i) Φ‖ ^ 2 = ∑ i, ∑ j, (v i * conj (v j) * ⟪Φ, a i (adjoint (a j) Φ)⟫_ℂ).re := by
    rw [← @inner_self_eq_norm_sq ℂ, adjoint_inner_left]
    simp only [map_sum, map_smulₛₗ, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, inner_sum, inner_smul_right, RingHom.id_apply]
    simp only [RCLike.re_eq_complex_re, ← Complex.re_sum]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have r : ‖(∑ i, v i • a i) Φ‖ ^ 2 = ∑ i, ∑ j, (v i * conj (v j) * ⟪Φ, adjoint (a j) (a i Φ)⟫_ℂ).re := by
    rw [← @inner_self_eq_norm_sq ℂ]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, inner_sum, sum_inner, inner_smul_right, inner_smul_left, adjoint_inner_right]
    simp only [RCLike.re_eq_complex_re, ← Complex.re_sum]
    congr 1
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have d : ‖adjoint (∑ i, v i • a i) Φ‖ ^ 2 - ‖(∑ i, v i • a i) Φ‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 * (‖adjoint (a i) Φ‖ ^ 2 - ‖a i Φ‖ ^ 2) := by
    rw [l, r, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · have e1 : ⟪Φ, a i (adjoint (a i) Φ)⟫_ℂ = ((‖adjoint (a i) Φ‖ ^ 2 : ℝ) : ℂ) := by
        rw [← adjoint_inner_left, inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      have e2 : ⟪Φ, adjoint (a i) (a i Φ)⟫_ℂ = ((‖a i Φ‖ ^ 2 : ℝ) : ℂ) := by
        rw [adjoint_inner_right, inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      have e3 : v i * conj (v i) = ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [e1, e2, e3, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
      ring
    · intro j _ hj
      have : a i (adjoint (a j) Φ) = adjoint (a j) (a i Φ) := congrArg (fun T : V →L[ℂ] V => T Φ) (hs i j hj.symm)
      rw [this, sub_self]
    · exact fun h => absurd (Finset.mem_univ i) h
  have b : ∑ i, ‖v i‖ ^ 2 * (‖adjoint (a i) Φ‖ ^ 2 - ‖a i Φ‖ ^ 2) ≤ ∑ i, ‖v i‖ ^ 2 * ‖Φ‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h : ‖adjoint (a i) Φ‖ ≤ 1 * ‖Φ‖ := (adjoint (a i)).le_of_opNorm_le (by rw [LinearIsometryEquiv.norm_map]; exact ha i) Φ
    rw [one_mul] at h
    have : ‖adjoint (a i) Φ‖ ^ 2 ≤ ‖Φ‖ ^ 2 := by gcongr
    nlinarith [sq_nonneg ‖a i Φ‖]
  rw [← Finset.sum_mul] at b
  linarith

theorem mean_calm (a : ι → V →L[ℂ] V) (ha : ∀ i, ‖a i‖ ≤ 1) (hs : Separate a) (Φ : V) :
    ‖adjoint (mean a) Φ‖ ^ 2 ≤ ‖mean a Φ‖ ^ 2 + (Fintype.card ι : ℝ)⁻¹ * ‖Φ‖ ^ 2 := by
  have e : mean a = ∑ i, (Fintype.card ι : ℂ)⁻¹ • a i := by rw [mean, Finset.smul_sum]
  have := calm a ha hs (fun _ => (Fintype.card ι : ℂ)⁻¹) Φ
  rw [← e] at this
  refine this.trans (le_of_eq ?_)
  congr 2
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · simp [h]
  · have p : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    simp only [norm_inv, Complex.norm_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
end gentle

#print axioms mean_apply
#print axioms shown_eq
#print axioms mean_sq
#print axioms accord_nonneg
#print axioms mean_le
#print axioms accord_le
#print axioms best
#print axioms reached
#print axioms needed
#print axioms only
#print axioms same
#print axioms bessel
#print axioms few
#print axioms group_inner
#print axioms observers
#print axioms quiet
#print axioms calm
#print axioms mean_calm
end Accord

#print axioms Accord.mean_sq
#print axioms Accord.accord_le
#print axioms Accord.best
#print axioms Accord.reached
#print axioms Accord.needed
#print axioms Accord.only
#print axioms Accord.same
#print axioms Accord.bessel
#print axioms Accord.few
#print axioms Accord.observers
#print axioms Accord.quiet
#print axioms Accord.calm
#print axioms Accord.mean_calm
