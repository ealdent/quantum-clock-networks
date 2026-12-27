import Divisions

/- When the division is unique. `Divisions` shows that the admissible
   divisions up to equivalence are the labels. Here are the consequences.
   The relation between divisions is reflexive, symmetric and transitive,
   and separate changes of basis of clock and rest leave a division in
   its class. Two divisions are equivalent exactly when the vectors seen
   from them are exchanged by changes of basis of clock and of rest that
   commute with the two energies, up to a phase: these are the orbits of
   Riakhovskiy's proof. All admissible divisions are equivalent exactly
   when the count is zero, and with a count of one or more there are two
   that are not. -/
namespace Unique
open Matrix Divisions
open scoped Kronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (m n : ι → ℕ) (ε : ι → ℝ)

/-- Every division is equivalent to itself. -/
theorem refl (Ω : Levels m × Levels n → ℂ)
    (W : Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ) : Equivalent m n ε Ω W W :=
  ⟨1, one_mem _, 1, one_mem _, 1, one_mem _, 1, by rw [Matrix.mul_one, Matrix.one_mul],
    by rw [one_kronecker_one, Matrix.one_mul, Matrix.mul_one], by simp,
    by rw [one_mulVec, one_smul]⟩

/-- **Separate changes of basis leave the division where it is.** A
    division moved by a change of basis of the clock and one of the rest
    is equivalent to the division before the move. -/
theorem product (Ω : Levels m × Levels n → ℂ)
    (W : Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ)
    (u : Matrix (Levels m) (Levels m) ℂ) (hu : u ∈ unitaryGroup (Levels m) ℂ)
    (v : Matrix (Levels n) (Levels n) ℂ) (hv : v ∈ unitaryGroup (Levels n) ℂ) :
    Equivalent m n ε Ω W (W * (u ⊗ₖ v)) :=
  ⟨1, one_mem _, star u, unitary.star_mem hu, star v, unitary.star_mem hv, 1,
    by rw [Matrix.mul_one, Matrix.one_mul],
    by rw [Matrix.one_mul, Matrix.mul_assoc, ← mul_kronecker_mul, mem_unitaryGroup_iff.mp hu,
      mem_unitaryGroup_iff.mp hv, one_kronecker_one, Matrix.mul_one], by simp,
    by rw [one_mulVec, one_smul]⟩

/-- The relation is symmetric. -/
theorem symm (Ω : Levels m × Levels n → ℂ)
    (W₁ W₂ : Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ)
    (h : Equivalent m n ε Ω W₁ W₂) : Equivalent m n ε Ω W₂ W₁ := by
  obtain ⟨U, hU, u, hu, v, hv, c, cU, eU, hc, oU⟩ := h
  have huv : u ⊗ₖ v ∈ unitaryGroup (Levels m × Levels n) ℂ := kronecker_mem_unitary hu hv
  have e : star u ⊗ₖ star v = star (u ⊗ₖ v) := by
    rw [star_eq_conjTranspose (u ⊗ₖ v), conjTranspose_kronecker, ← star_eq_conjTranspose,
      ← star_eq_conjTranspose]
  refine ⟨star U, unitary.star_mem hU, star u, unitary.star_mem hu, star v, unitary.star_mem hv,
    star c, star_commutes _ U hU cU, ?_, ?_, ?_⟩
  · rw [e]
    calc star U * W₂ = star U * (W₂ * ((u ⊗ₖ v) * star (u ⊗ₖ v))) := by
          rw [mem_unitaryGroup_iff.mp huv, Matrix.mul_one]
      _ = star U * (U * W₁) * star (u ⊗ₖ v) := by
          rw [eU]
          simp only [Matrix.mul_assoc]
      _ = W₁ * star (u ⊗ₖ v) := by
          rw [← Matrix.mul_assoc (star U), mem_unitaryGroup_iff'.mp hU, Matrix.one_mul]
  · rw [star_star, mul_comm]
    exact hc
  · calc star U *ᵥ Ω = star U *ᵥ ((star c * c) • Ω) := by rw [hc, one_smul]
      _ = star c • (star U *ᵥ (c • Ω)) := by rw [MulAction.mul_smul, mulVec_smul]
      _ = star c • (star U *ᵥ (U *ᵥ Ω)) := by rw [oU]
      _ = star c • Ω := by rw [mulVec_mulVec, mem_unitaryGroup_iff'.mp hU, one_mulVec]

/-- The relation is transitive. -/
theorem trans (Ω : Levels m × Levels n → ℂ)
    (W₁ W₂ W₃ : Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ)
    (h : Equivalent m n ε Ω W₁ W₂) (k : Equivalent m n ε Ω W₂ W₃) :
    Equivalent m n ε Ω W₁ W₃ := by
  obtain ⟨U, hU, u, hu, v, hv, c, cU, eU, hc, oU⟩ := h
  obtain ⟨U', hU', u', hu', v', hv', c', cU', eU', hc', oU'⟩ := k
  refine ⟨U' * U, mul_mem hU' hU, u' * u, mul_mem hu' hu, v' * v, mul_mem hv' hv, c' * c,
    ?_, ?_, ?_, ?_⟩
  · calc constraint m n ε * (U' * U) = constraint m n ε * U' * U := by rw [Matrix.mul_assoc]
      _ = U' * (constraint m n ε * U) := by rw [cU', Matrix.mul_assoc]
      _ = _ := by rw [cU, Matrix.mul_assoc]
  · calc U' * U * W₁ = U' * (U * W₁) := by rw [Matrix.mul_assoc]
      _ = U' * W₂ * (u ⊗ₖ v) := by rw [eU, Matrix.mul_assoc]
      _ = W₃ * ((u' ⊗ₖ v') * (u ⊗ₖ v)) := by rw [eU', Matrix.mul_assoc]
      _ = _ := by rw [← mul_kronecker_mul]
  · rw [star_mul', mul_mul_mul_comm, hc', hc, mul_one]
  · rw [← mulVec_mulVec, oU, mulVec_smul, oU', smul_smul, mul_comm]

/-- **The classes are the orbits of the source.** Let two divisions be
    the first one moved by symmetries `M₁` and `M₂` of the constraint, up
    to separate changes of basis. They are equivalent exactly when the
    vectors seen from them, `star M₁ *ᵥ Ω` and `star M₂ *ᵥ Ω`, are
    exchanged by a change of basis of the clock and one of the rest that
    commute with the two energies, up to a phase. -/
theorem orbit_iff (Ω : Levels m × Levels n → ℂ) (nΩ : star Ω ⬝ᵥ Ω = 1)
    (W₁ W₂ M₁ M₂ : Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ)
    (hM₁ : M₁ ∈ unitaryGroup (Levels m × Levels n) ℂ)
    (hM₂ : M₂ ∈ unitaryGroup (Levels m × Levels n) ℂ)
    (u₁ u₂ : Matrix (Levels m) (Levels m) ℂ) (v₁ v₂ : Matrix (Levels n) (Levels n) ℂ)
    (hu₁ : u₁ ∈ unitaryGroup (Levels m) ℂ) (hu₂ : u₂ ∈ unitaryGroup (Levels m) ℂ)
    (hv₁ : v₁ ∈ unitaryGroup (Levels n) ℂ) (hv₂ : v₂ ∈ unitaryGroup (Levels n) ℂ)
    (c₁ : constraint m n ε * M₁ = M₁ * constraint m n ε)
    (c₂ : constraint m n ε * M₂ = M₂ * constraint m n ε)
    (e₁ : W₁ = M₁ * (u₁ ⊗ₖ v₁)) (e₂ : W₂ = M₂ * (u₂ ⊗ₖ v₂)) :
    Equivalent m n ε Ω W₁ W₂ ↔
      ∃ p ∈ unitaryGroup (Levels m) ℂ, ∃ q ∈ unitaryGroup (Levels n) ℂ, ∃ c : ℂ,
        Kernel.energy m ε * p = p * Kernel.energy m ε ∧
        Kernel.energy n (-ε) * q = q * Kernel.energy n (-ε) ∧ star c * c = 1 ∧
        (p ⊗ₖ q) *ᵥ (star M₁ *ᵥ Ω) = c • (star M₂ *ᵥ Ω) := by
  haveI := nonempty_of_unit Ω nΩ
  haveI : Nonempty (Levels m) := ⟨(Classical.arbitrary (Levels m × Levels n)).1⟩
  haveI : Nonempty (Levels n) := ⟨(Classical.arbitrary (Levels m × Levels n)).2⟩
  have h₁ : u₁ ⊗ₖ v₁ ∈ unitaryGroup (Levels m × Levels n) ℂ := kronecker_mem_unitary hu₁ hv₁
  constructor
  · rintro ⟨U, hU, u, hu, v, hv, c, cU, eU, hc, oU⟩
    have hp : u₂ * u * star u₁ ∈ unitaryGroup (Levels m) ℂ :=
      mul_mem (mul_mem hu₂ hu) (unitary.star_mem hu₁)
    have hq : v₂ * v * star v₁ ∈ unitaryGroup (Levels n) ℂ :=
      mul_mem (mul_mem hv₂ hv) (unitary.star_mem hv₁)
    have key : star M₂ * U * M₁ = (u₂ * u * star u₁) ⊗ₖ (v₂ * v * star v₁) := by
      have a : star M₂ * U * M₁ * (u₁ ⊗ₖ v₁) = (u₂ ⊗ₖ v₂) * (u ⊗ₖ v) := by
        calc star M₂ * U * M₁ * (u₁ ⊗ₖ v₁) = star M₂ * (U * (M₁ * (u₁ ⊗ₖ v₁))) := by
              simp only [Matrix.mul_assoc]
          _ = star M₂ * (M₂ * (u₂ ⊗ₖ v₂) * (u ⊗ₖ v)) := by rw [← e₁, eU, e₂]
          _ = star M₂ * M₂ * (u₂ ⊗ₖ v₂) * (u ⊗ₖ v) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [mem_unitaryGroup_iff'.mp hM₂, Matrix.one_mul]
      calc star M₂ * U * M₁ = star M₂ * U * M₁ * ((u₁ ⊗ₖ v₁) * star (u₁ ⊗ₖ v₁)) := by
            rw [mem_unitaryGroup_iff.mp h₁, Matrix.mul_one]
        _ = star M₂ * U * M₁ * (u₁ ⊗ₖ v₁) * star (u₁ ⊗ₖ v₁) := by rw [← Matrix.mul_assoc]
        _ = (u₂ ⊗ₖ v₂) * (u ⊗ₖ v) * (star u₁ ⊗ₖ star v₁) := by
            rw [a, star_eq_conjTranspose (u₁ ⊗ₖ v₁), conjTranspose_kronecker,
              ← star_eq_conjTranspose, ← star_eq_conjTranspose]
        _ = _ := by rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    have cpq : constraint m n ε * ((u₂ * u * star u₁) ⊗ₖ (v₂ * v * star v₁))
        = ((u₂ * u * star u₁) ⊗ₖ (v₂ * v * star v₁)) * constraint m n ε := by
      rw [← key]
      have c₂' := star_commutes _ M₂ hM₂ c₂
      calc constraint m n ε * (star M₂ * U * M₁)
          = constraint m n ε * star M₂ * U * M₁ := by simp only [Matrix.mul_assoc]
        _ = star M₂ * (constraint m n ε * U) * M₁ := by
            rw [c₂']
            simp only [Matrix.mul_assoc]
        _ = star M₂ * U * (constraint m n ε * M₁) := by
            rw [cU]
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [c₁]
            simp only [Matrix.mul_assoc]
    obtain ⟨cp, cq⟩ :=
      (Splits.product_iff (Kernel.energy m ε) _ (Kernel.energy n (-ε)) _ hp hq).mp cpq
    refine ⟨_, hp, _, hq, c, cp, cq, hc, ?_⟩
    rw [← key, mulVec_mulVec, Matrix.mul_assoc, mem_unitaryGroup_iff.mp hM₁, Matrix.mul_one,
      ← mulVec_mulVec, oU, mulVec_smul]
  · rintro ⟨p, hp, q, hq, c, cp, cq, hc, o⟩
    have hpq : p ⊗ₖ q ∈ unitaryGroup (Levels m × Levels n) ℂ := kronecker_mem_unitary hp hq
    have cpq : constraint m n ε * (p ⊗ₖ q) = (p ⊗ₖ q) * constraint m n ε :=
      (Splits.product_iff (Kernel.energy m ε) p (Kernel.energy n (-ε)) q hp hq).mpr ⟨cp, cq⟩
    have c₁' := star_commutes _ M₁ hM₁ c₁
    have a : u₂ * (star u₂ * p * u₁) = p * u₁ := by
      simp only [← Matrix.mul_assoc]
      rw [mem_unitaryGroup_iff.mp hu₂, Matrix.one_mul]
    have b : v₂ * (star v₂ * q * v₁) = q * v₁ := by
      simp only [← Matrix.mul_assoc]
      rw [mem_unitaryGroup_iff.mp hv₂, Matrix.one_mul]
    refine ⟨M₂ * (p ⊗ₖ q) * star M₁, mul_mem (mul_mem hM₂ hpq) (unitary.star_mem hM₁),
      star u₂ * p * u₁, mul_mem (mul_mem (unitary.star_mem hu₂) hp) hu₁,
      star v₂ * q * v₁, mul_mem (mul_mem (unitary.star_mem hv₂) hq) hv₁, c, ?_, ?_, hc, ?_⟩
    · calc constraint m n ε * (M₂ * (p ⊗ₖ q) * star M₁)
          = constraint m n ε * M₂ * (p ⊗ₖ q) * star M₁ := by simp only [Matrix.mul_assoc]
        _ = M₂ * (constraint m n ε * (p ⊗ₖ q)) * star M₁ := by
            rw [c₂]
            simp only [Matrix.mul_assoc]
        _ = M₂ * (p ⊗ₖ q) * (constraint m n ε * star M₁) := by
            rw [cpq]
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [c₁']
            simp only [Matrix.mul_assoc]
    · calc M₂ * (p ⊗ₖ q) * star M₁ * W₁
          = M₂ * (p ⊗ₖ q) * (star M₁ * M₁) * (u₁ ⊗ₖ v₁) := by
            rw [e₁]
            simp only [Matrix.mul_assoc]
        _ = M₂ * ((p ⊗ₖ q) * (u₁ ⊗ₖ v₁)) := by
            rw [mem_unitaryGroup_iff'.mp hM₁, Matrix.mul_one, Matrix.mul_assoc]
        _ = M₂ * ((u₂ * (star u₂ * p * u₁)) ⊗ₖ (v₂ * (star v₂ * q * v₁))) := by
            rw [a, b, mul_kronecker_mul]
        _ = M₂ * ((u₂ ⊗ₖ v₂) * ((star u₂ * p * u₁) ⊗ₖ (star v₂ * q * v₁))) := by
            rw [mul_kronecker_mul]
        _ = _ := by rw [e₂, Matrix.mul_assoc M₂]
    · calc (M₂ * (p ⊗ₖ q) * star M₁) *ᵥ Ω = M₂ *ᵥ ((p ⊗ₖ q) *ᵥ (star M₁ *ᵥ Ω)) := by
            simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = c • (M₂ *ᵥ (star M₂ *ᵥ Ω)) := by rw [o, mulVec_smul]
        _ = c • Ω := by rw [mulVec_mulVec, mem_unitaryGroup_iff.mp hM₂, one_mulVec]

omit [DecidableEq ι] in
/-- If the labels take no real number, there is one label at most. -/
theorem one_label (r : ι → ℕ) (h : Module.finrank ℝ (vectorSpan ℝ (Family.Labels r)) = 0)
    (s : ∀ e, Fin (r e) → ℝ) (hs : s ∈ Family.Labels r) (s' : ∀ e, Fin (r e) → ℝ)
    (hs' : s' ∈ Family.Labels r) : s = s' := by
  have d := vsub_mem_vectorSpan ℝ hs hs'
  rw [Submodule.finrank_eq_zero.mp h, Submodule.mem_bot] at d
  exact vsub_eq_zero_iff_eq.mp d

omit [DecidableEq ι] in
/-- If the labels take a real number or more, there are two of them. -/
theorem two_labels (r : ι → ℕ) (h : Module.finrank ℝ (vectorSpan ℝ (Family.Labels r)) ≠ 0) :
    ∃ s ∈ Family.Labels r, ∃ s' ∈ Family.Labels r, s ≠ s' := by
  by_contra none
  push_neg at none
  apply h
  have bot : vectorSpan ℝ (Family.Labels r) = ⊥ := by
    rw [vectorSpan_def, Submodule.span_eq_bot]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [none a ha b hb]
    exact vsub_self _
  rw [bot, finrank_bot]

omit [DecidableEq ι] in
/-- The count is zero exactly when clock and rest share one energy at
    most and one of the two has a single level there. -/
theorem count_zero_iff :
    (Fintype.card {e // 0 < m e ∧ 0 < n e} - 1) + ∑ e, (min (m e) (n e) - 1) = 0
      ↔ Fintype.card {e // 0 < m e ∧ 0 < n e} ≤ 1 ∧ ∀ e, min (m e) (n e) ≤ 1 := by
  rw [Nat.add_eq_zero_iff, Nat.sub_eq_zero_iff_le, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, forall_const, Nat.sub_eq_zero_iff_le]

/-- **The division is unique exactly when the count is zero.** For a
    physical vector of length one, all admissible divisions are
    equivalent exactly when `(B - 1) + ∑ e, (min (m e) (n e) - 1)` is
    zero. -/
theorem unique_iff (hε : Function.Injective ε) (Ω : Levels m × Levels n → ℂ)
    (hΩ : constraint m n ε *ᵥ Ω = 0) (nΩ : star Ω ⬝ᵥ Ω = 1) :
    (∀ W₁ W₂, Admissible m n ε W₁ → Admissible m n ε W₂ → Equivalent m n ε Ω W₁ W₂)
      ↔ (Fintype.card {e // 0 < m e ∧ 0 < n e} - 1) + ∑ e, (min (m e) (n e) - 1) = 0 := by
  rw [← Orbits.count m n]
  constructor
  · intro h
    by_contra hne
    obtain ⟨s₁, hs₁, s₂, hs₂, d⟩ := two_labels _ hne
    obtain ⟨W₁, a₁, l₁⟩ := label_reached m n ε hε Ω hΩ nΩ s₁ hs₁
    obtain ⟨W₂, a₂, l₂⟩ := label_reached m n ε hε Ω hΩ nΩ s₂ hs₂
    exact d (label_eq m n ε hε Ω nΩ W₁ W₂ s₁ s₂ hs₁ hs₂ l₁ l₂ (h W₁ W₂ a₁ a₂))
  · intro h W₁ W₂ a₁ a₂
    obtain ⟨s₁, hs₁, l₁⟩ := has_label m n ε hε Ω hΩ nΩ W₁ a₁
    obtain ⟨s₂, hs₂, l₂⟩ := has_label m n ε hε Ω hΩ nΩ W₂ a₂
    have e := one_label _ h s₁ hs₁ s₂ hs₂
    subst e
    exact equivalent_of_label m n ε Ω W₁ W₂ s₁ l₁ l₂

/-- **With a count of one or more the division is not unique.** For
    every physical vector of length one there are two admissible
    divisions that are not equivalent. -/
theorem ambiguous (hε : Function.Injective ε) (Ω : Levels m × Levels n → ℂ)
    (hΩ : constraint m n ε *ᵥ Ω = 0) (nΩ : star Ω ⬝ᵥ Ω = 1)
    (h : 1 ≤ (Fintype.card {e // 0 < m e ∧ 0 < n e} - 1) + ∑ e, (min (m e) (n e) - 1)) :
    ∃ W₁ W₂, Admissible m n ε W₁ ∧ Admissible m n ε W₂ ∧ ¬ Equivalent m n ε Ω W₁ W₂ := by
  by_contra none
  push_neg at none
  have z := (unique_iff m n ε hε Ω hΩ nΩ).mp none
  omega

/-- Two energies shared by clock and rest are enough. -/
theorem two_blocks (hε : Function.Injective ε) (Ω : Levels m × Levels n → ℂ)
    (hΩ : constraint m n ε *ᵥ Ω = 0) (nΩ : star Ω ⬝ᵥ Ω = 1)
    (h : 2 ≤ Fintype.card {e // 0 < m e ∧ 0 < n e}) :
    ∃ W₁ W₂, Admissible m n ε W₁ ∧ Admissible m n ε W₂ ∧ ¬ Equivalent m n ε Ω W₁ W₂ :=
  ambiguous m n ε hε Ω hΩ nΩ (by omega)

#print axioms refl
#print axioms product
#print axioms symm
#print axioms trans
#print axioms orbit_iff
#print axioms one_label
#print axioms two_labels
#print axioms count_zero_iff
#print axioms unique_iff
#print axioms ambiguous
#print axioms two_blocks
end Unique
