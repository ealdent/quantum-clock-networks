import Sizeweight

/- **In every state of a universe with one size, the content follows Schrödinger's equation, both while the universe expands and while it contracts.**

**What is proved.** `Ψ` is any solution of the equation without time. Nothing is asked of it. At every size its expanding part is what Schrödinger's equation makes of the expanding part at the first size (`expands`). For the contracting part the same holds with the sizes in the opposite order (`contracts`). The square of the error is at most `number / K²` times the weight of both parts at the first size, and `number` is written out. It does not depend on the state. The difference of the two weights is the same at every size, exactly (`kept_amount`). A universe that only expands at one size has no contracting part at the others, up to `1 / K` (`goes_on`).

**In numbers.** For a hydrogen atom, a space as large as what we can see, and the sizes from `1 / 1100` to today, this bound is below `10 ^ (-44)`. The true error is about `10 ^ (-54)`. The bound of `Anyuniverse` was useless for such a universe. See `everysize.py`.

What this does not show. The error is compared with the weight of both parts. If one part is very weak, the bound says little about it. The energy `h` is the spread around the mean, and the true error is about the square of it in units of the Planck energy. So `h` has to stay well below the Planck energy, which is the energy of 20 micrograms. All matter of the universe together is not known so well. `Amounts` removes this limit for everything whose amount never changes. -/
namespace Everysize
open scoped InnerProductSpace
open Set OneTime ContinuousLinearMap Anyinside Askedsizes Branches Branchtime Onesize Sizeweight Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The slope of the energy for one step of the size. -/
noncomputable def pullS (p p₁ : ℝ → ℝ) (h h₁ : ℝ → W →L[ℂ] W) (a : ℝ) : W →L[ℂ] W := (p a)⁻¹ • h₁ a + (-p₁ a / p a ^ 2) • h a

/-- The slope of what passes from the contracting part into the expanding one. -/
noncomputable def intoS (p p₁ p₂ : ℝ → ℝ) (h h₁ : ℝ → W →L[ℂ] W) (a : ℝ) : W →L[ℂ] W := (p₂ a / (2 * p a) - p₁ a ^ 2 / (2 * p a ^ 2)) • 1 - Complex.I • pullS p p₁ h h₁ a

/-- The slope of what passes from the expanding part into the contracting one. -/
noncomputable def backS (p p₁ p₂ : ℝ → ℝ) (h h₁ : ℝ → W →L[ℂ] W) (a : ℝ) : W →L[ℂ] W := (p₂ a / (2 * p a) - p₁ a ^ 2 / (2 * p a ^ 2)) • 1 + Complex.I • pullS p p₁ h h₁ a

variable [CompleteSpace W] {K α β δ P P₂ M M₁ : ℝ} {p p₁ p₂ σ l l₁ : ℝ → ℝ} {h h₁ : ℝ → W →L[ℂ] W} {Ψ G : ℝ → W}

theorem pull_moves (q : Calm K p p₁ p₂ σ l l₁ h h₁ α β δ P P₂ M M₁) {a : ℝ} (ha : a ∈ Icc α β) : HasDerivAt (pull p h) (pullS p p₁ h h₁ a) a :=
  ((q.dp a ha).inv (q.pos ha).ne').smul (q.dh a ha)

theorem half_moves (q : Calm K p p₁ p₂ σ l l₁ h h₁ α β δ P P₂ M M₁) {a : ℝ} (ha : a ∈ Icc α β) : HasDerivAt (fun a => p₁ a / (2 * p a)) (p₂ a / (2 * p a) - p₁ a ^ 2 / (2 * p a ^ 2)) a := by
  have p0 := q.pos ha
  refine ((q.dp₁ a ha).div ((q.dp a ha).const_mul 2) (by positivity)).congr_deriv ?_
  field_simp

theorem into_moves (q : Calm K p p₁ p₂ σ l l₁ h h₁ α β δ P P₂ M M₁) {a : ℝ} (ha : a ∈ Icc α β) : HasDerivAt (into p p₁ h) (intoS p p₁ p₂ h h₁ a) a :=
  ((half_moves q ha).smul_const (1 : W →L[ℂ] W)).sub ((pull_moves q ha).const_smul Complex.I)

theorem back_moves (q : Calm K p p₁ p₂ σ l l₁ h h₁ α β δ P P₂ M M₁) {a : ℝ} (ha : a ∈ Icc α β) : HasDerivAt (back p p₁ h) (backS p p₁ p₂ h h₁ a) a :=
  ((half_moves q ha).smul_const (1 : W →L[ℂ] W)).add ((pull_moves q ha).const_smul Complex.I)

omit [CompleteSpace W] in
theorem one_le : ‖(1 : W →L[ℂ] W)‖ ≤ 1 := ContinuousLinearMap.norm_id_le

/-- The energy of the content for one step of the size is its own energy. -/
theorem pull_self (q : Calm K p p₁ p₂ σ l l₁ h h₁ α β δ P P₂ M M₁) {a : ℝ} (ha : a ∈ Icc α β) : adjoint (pull p h a) = pull p h a := by
  ext x
  refine ext_inner_right ℂ fun y => ?_
  rw [adjoint_inner_left, pull, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_right, inner_smul_left, Complex.conj_ofReal]
  rw [← adjoint_inner_left, q.self a ha]

theorem pull_le (q : Calm K p p₁ p₂ σ l l₁ h h₁ α β δ P P₂ M M₁) {a : ℝ} (ha : a ∈ Icc α β) : ‖pull p h a‖ ≤ M / δ := by
  have p0 := q.pos ha
  have M0 := (norm_nonneg _).trans (q.hM a ha)
  rw [pull, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos p0, div_eq_inv_mul]
  exact mul_le_mul (inv_anti₀ q.δ0 (q.low a ha)) (q.hM a ha) (norm_nonneg _) (inv_nonneg.mpr q.δ0.le)

theorem half_le (q : Calm K p p₁ p₂ σ l l₁ h h₁ α β δ P P₂ M M₁) {a : ℝ} (ha : a ∈ Icc α β) : |p₁ a / (2 * p a)| ≤ P / (2 * δ) := by
  have p0 := q.pos ha
  have P0 := (abs_nonneg _).trans (q.hP a ha)
  have δ0 := q.δ0
  have := q.low a ha
  rw [abs_div, abs_of_pos (by positivity : 0 < 2 * p a)]
  have := q.hP a ha
  gcongr

theorem into_le (q : Calm K p p₁ p₂ σ l l₁ h h₁ α β δ P P₂ M M₁) {a : ℝ} (ha : a ∈ Icc α β) : ‖into p p₁ h a‖ ≤ P / (2 * δ) + M / δ ∧ ‖back p p₁ h a‖ ≤ P / (2 * δ) + M / δ := by
  have u : ‖(p₁ a / (2 * p a)) • (1 : W →L[ℂ] W)‖ ≤ P / (2 * δ) := by
    rw [norm_smul, Real.norm_eq_abs]
    have := mul_le_mul (half_le q ha) (one_le (W := W)) (norm_nonneg _) ((abs_nonneg _).trans (half_le q ha))
    rwa [mul_one] at this
  have v : ‖Complex.I • pull p h a‖ ≤ M / δ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact pull_le q ha
  exact ⟨(norm_sub_le _ _).trans (add_le_add u v), (norm_add_le _ _).trans (add_le_add u v)⟩

/-- How large the slopes of the passing are. -/
noncomputable def slopes (δ P P₂ M M₁ : ℝ) : ℝ := P₂ / (2 * δ) + P ^ 2 / (2 * δ ^ 2) + (M₁ / δ + P / δ ^ 2 * M)

theorem intoS_le (q : Calm K p p₁ p₂ σ l l₁ h h₁ α β δ P P₂ M M₁) {a : ℝ} (ha : a ∈ Icc α β) : ‖intoS p p₁ p₂ h h₁ a‖ ≤ slopes δ P P₂ M M₁ ∧ ‖backS p p₁ p₂ h h₁ a‖ ≤ slopes δ P P₂ M M₁ := by
  have p0 := q.pos ha
  have δ0 := q.δ0
  have d := q.low a ha
  have hP := q.hP a ha
  have hP₂ := q.hP₂ a ha
  have P0 := (abs_nonneg _).trans hP
  have P20 := (abs_nonneg _).trans hP₂
  have M0 := (norm_nonneg _).trans (q.hM a ha)
  have M10 := (norm_nonneg _).trans (q.hM₁ a ha)
  have e1 : |p₂ a / (2 * p a) - p₁ a ^ 2 / (2 * p a ^ 2)| ≤ P₂ / (2 * δ) + P ^ 2 / (2 * δ ^ 2) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos (by positivity : 0 < 2 * p a)]
      gcongr
    · rw [abs_div, abs_of_pos (by positivity : 0 < 2 * p a ^ 2), abs_of_nonneg (sq_nonneg _), ← sq_abs]
      gcongr
  have u : ‖(p₂ a / (2 * p a) - p₁ a ^ 2 / (2 * p a ^ 2)) • (1 : W →L[ℂ] W)‖ ≤ P₂ / (2 * δ) + P ^ 2 / (2 * δ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs]
    have := mul_le_mul e1 (one_le (W := W)) (norm_nonneg _) ((abs_nonneg _).trans e1)
    rwa [mul_one] at this
  have v : ‖Complex.I • pullS p p₁ h h₁ a‖ ≤ M₁ / δ + P / δ ^ 2 * M := by
    rw [norm_smul, Complex.norm_I, one_mul, pullS]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos p0, div_eq_inv_mul]
      exact mul_le_mul (inv_anti₀ δ0 d) (q.hM₁ a ha) (norm_nonneg _) (inv_nonneg.mpr δ0.le)
    · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by positivity : 0 < p a ^ 2)]
      refine mul_le_mul ?_ (q.hM a ha) (norm_nonneg _) (by positivity)
      gcongr
  exact ⟨(norm_sub_le _ _).trans (add_le_add u v), (norm_add_le _ _).trans (add_le_add u v)⟩

theorem mild_up (q : Calm K p p₁ p₂ σ l l₁ h h₁ α β δ P P₂ M M₁) : Mild σ p p₁ (pull p h) (into p p₁ h) (intoS p p₁ p₂ h h₁) (back p p₁ h) α β δ (M / δ) (P / (2 * δ) + M / δ) (slopes δ P P₂ M M₁) P where
  δ0 := q.δ0
  phase := q.dσ
  low a ha := (q.low a ha).trans (le_abs_self _)
  dp := q.dp
  hP := q.hP
  self _ ha := pull_self q ha
  hk _ ha := pull_le q ha
  hD _ ha := (into_le q ha).1
  hE _ ha := (into_le q ha).2
  dD _ ha := into_moves q ha
  hD₁ _ ha := (intoS_le q ha).1

theorem mild_down (q : Calm K p p₁ p₂ σ l l₁ h h₁ α β δ P P₂ M M₁) : Mild (fun a => -σ a) (fun a => -p a) (fun a => -p₁ a) (fun a => -pull p h a) (back p p₁ h) (backS p p₁ p₂ h h₁) (into p p₁ h) α β δ (M / δ) (P / (2 * δ) + M / δ) (slopes δ P P₂ M M₁) P where
  δ0 := q.δ0
  phase a ha := (q.dσ a ha).neg
  low a ha := by
    rw [abs_neg]
    exact (q.low a ha).trans (le_abs_self _)
  dp a ha := (q.dp a ha).neg
  hP a ha := by
    rw [abs_neg]
    exact q.hP a ha
  self a ha := by rw [map_neg, pull_self q ha]
  hk a ha := by
    rw [norm_neg]
    exact pull_le q ha
  hD _ ha := (into_le q ha).2
  hE _ ha := (into_le q ha).1
  dD _ ha := back_moves q ha
  hD₁ _ ha := (intoS_le q ha).2

/-- The number in the error. It does not contain `K`. It bounds the square of the error, and for large energies of the content it grows like their fourth power, so the error itself grows like the square. The numbers `s` and `T` are the value of `p` at the first size and the range of the sizes, and `L` is the change of `l`. -/
noncomputable def number (δ P P₂ M M₁ s T L : ℝ) : ℝ := bound T δ (M / δ) (P / (2 * δ) + M / δ) (slopes δ P P₂ M M₁) P * (3 * (s / δ) * Real.exp (4 * L + 1))

/-- **In every state the expanding part follows Schrödinger's equation at all sizes.** Nothing is asked of the state. The error is of the order `1 / K`. -/
theorem expands (ab : α < β) (q : Calm K p p₁ p₂ σ l l₁ h h₁ α β δ P P₂ M M₁) (o : Timeless K p h α β Ψ G) {v : ℝ → W} (start : v α = growing K p σ Ψ G α)
    (law : ∀ a ∈ Icc α β, HasDerivAt v (-(Complex.I • pull p h a (v a))) a) {a : ℝ} (ha : a ∈ Icc α β) :
    ‖growing K p σ Ψ G a - v a‖ ^ 2 ≤ number δ P P₂ M M₁ (p α) (β - α) (l β - l α) / K ^ 2 * weight (growing K p σ Ψ G) (shrinking K p σ Ψ G) α := by
  refine (near q.K0 ab (mild_up q) (parts q.K0 o (fun _ h => q.pos h) q.dp q.dσ) (fun _ h => weight_le q o h) start law ha).trans (le_of_eq ?_)
  rw [number]
  ring

/-- **In every state the contracting part follows Schrödinger's equation with the sizes in the opposite order.** -/
theorem contracts (ab : α < β) (q : Calm K p p₁ p₂ σ l l₁ h h₁ α β δ P P₂ M M₁) (o : Timeless K p h α β Ψ G) {v : ℝ → W} (start : v α = shrinking K p σ Ψ G α)
    (law : ∀ a ∈ Icc α β, HasDerivAt v (Complex.I • pull p h a (v a)) a) {a : ℝ} (ha : a ∈ Icc α β) :
    ‖shrinking K p σ Ψ G a - v a‖ ^ 2 ≤ number δ P P₂ M M₁ (p α) (β - α) (l β - l α) / K ^ 2 * weight (growing K p σ Ψ G) (shrinking K p σ Ψ G) α := by
  have sw : ∀ s, weight (shrinking K p σ Ψ G) (growing K p σ Ψ G) s = weight (growing K p σ Ψ G) (shrinking K p σ Ψ G) s := fun s => add_comm _ _
  refine (near q.K0 ab (mild_down q) (parts q.K0 o (fun _ h => q.pos h) q.dp q.dσ).swap (fun s h => by
    rw [sw]
    exact weight_le q o h) start (fun a ha => (law a ha).congr_deriv (by rw [ContinuousLinearMap.neg_apply, smul_neg, neg_neg])) ha).trans (le_of_eq ?_)
  rw [number]
  ring

/-- **The expanding part weighs more than the contracting part by the same amount at every size.** This holds exactly. -/
theorem kept_amount (q : Calm K p p₁ p₂ σ l l₁ h h₁ α β δ P P₂ M M₁) (o : Timeless K p h α β Ψ G) {a : ℝ} (ha : a ∈ Icc α β) :
    ‖growing K p σ Ψ G a‖ ^ 2 - ‖shrinking K p σ Ψ G a‖ ^ 2 = ‖growing K p σ Ψ G α‖ ^ 2 - ‖shrinking K p σ Ψ G α‖ ^ 2 :=
  kept (parts q.K0 o (fun _ h => q.pos h) q.dp q.dσ) (fun _ h => pull_self q h) (fun a ha => by
    ext x
    refine ext_inner_right ℂ fun y => ?_
    have s : ⟪x, pull p h a y⟫_ℂ = ⟪pull p h a x, y⟫_ℂ := by rw [← adjoint_inner_left, pull_self q ha]
    rw [adjoint_inner_left, into, back, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      ← Complex.coe_smul, ← Complex.coe_smul, inner_sub_right, inner_add_left, inner_smul_right, inner_smul_right, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_I, s]
    simp only [ContinuousLinearMap.one_apply]
    ring) ha

/-- **A universe that only expands at one size goes on expanding.** The contracting part stays as small as `1 / K`. -/
theorem goes_on (ab : α < β) (q : Calm K p p₁ p₂ σ l l₁ h h₁ α β δ P P₂ M M₁) (o : Timeless K p h α β Ψ G) (only : shrinking K p σ Ψ G α = 0) {a : ℝ} (ha : a ∈ Icc α β) :
    ‖shrinking K p σ Ψ G a‖ ^ 2 ≤ number δ P P₂ M M₁ (p α) (β - α) (l β - l α) / K ^ 2 * ‖growing K p σ Ψ G α‖ ^ 2 := by
  have n := contracts ab q o (v := fun _ => 0) only.symm (fun a _ => (hasDerivAt_const a (0 : W)).congr_deriv (by rw [map_zero, smul_zero])) ha
  rwa [sub_zero, weight, only, norm_zero, zero_pow two_ne_zero, add_zero] at n

#print axioms pull_moves
#print axioms half_moves
#print axioms into_moves
#print axioms back_moves
#print axioms one_le
#print axioms pull_self
#print axioms pull_le
#print axioms half_le
#print axioms into_le
#print axioms intoS_le
#print axioms mild_up
#print axioms mild_down
#print axioms expands
#print axioms contracts
#print axioms kept_amount
#print axioms goes_on
end Everysize
