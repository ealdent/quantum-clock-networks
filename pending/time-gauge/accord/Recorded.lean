import Accord

/- **A clock that is weighed has no part in time.** The energy of a clock is its weight. If something else has a record of this energy, then the clock agrees with nothing that leaves the record alone. The reason is that turning the hand of the clock does the same to the state as an action on the record. So the position of the hand says nothing about anything else. -/
namespace Recorded
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **The general form.** `U` turns the hand `a` of the clock by `u` and does nothing to `X`. `W` is an action on something else, which touches neither the clock nor `X`. If both do almost the same to the state, then `a` and `X` do not agree. -/
theorem lost {a X W : V →L[ℂ] V} (U : V →ₗᵢ[ℂ] V) {u : ℂ} (ha : ∀ v, a (U v) = u • U (a v)) (hX : ∀ v, X (U v) = U (X v))
    (iso : ∀ v w, ⟪W v, W w⟫_ℂ = ⟪v, w⟫_ℂ) (Wa : ∀ v, a (W v) = W (a v)) (WX : ∀ v, X (W v) = W (X v)) (na : ‖a‖ ≤ 1) (nX : ‖X‖ ≤ 1) {Ψ : V} (hΨ : ‖Ψ‖ = 1) {δ : ℝ} (hδ : ‖U Ψ - W Ψ‖ ≤ δ) :
    ‖1 - u‖ * ‖⟪X Ψ, a Ψ⟫_ℂ‖ ≤ 2 * δ := by
  have e1 : ⟪X (W Ψ), a (W Ψ)⟫_ℂ = ⟪X Ψ, a Ψ⟫_ℂ := by rw [Wa, WX, iso]
  have e2 : ⟪X (U Ψ), a (U Ψ)⟫_ℂ = u * ⟪X Ψ, a Ψ⟫_ℂ := by rw [ha, hX, inner_smul_right, U.inner_map_map]
  have nW : ‖W Ψ‖ = 1 := by
    have h1 := @inner_self_eq_norm_sq ℂ V _ _ _ (W Ψ)
    rw [iso, @inner_self_eq_norm_sq ℂ, hΨ] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by linarith)
  have d : (1 - u) * ⟪X Ψ, a Ψ⟫_ℂ = -(⟪X (U Ψ - W Ψ), a (U Ψ)⟫_ℂ + ⟪X (W Ψ), a (U Ψ - W Ψ)⟫_ℂ) := by
    simp only [map_sub, inner_sub_left, inner_sub_right, e1, e2]
    ring
  rw [← norm_mul, d, norm_neg]
  have nU : ‖U Ψ‖ = 1 := by rw [U.norm_map, hΨ]
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have b : ∀ (T : V →L[ℂ] V), ‖T‖ ≤ 1 → ∀ v, ‖T v‖ ≤ ‖v‖ := fun T hT v => (T.le_of_opNorm_le hT v).trans_eq (one_mul _)
  calc _ ≤ ‖X (U Ψ - W Ψ)‖ * ‖a (U Ψ)‖ + ‖X (W Ψ)‖ * ‖a (U Ψ - W Ψ)‖ := (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ ≤ δ * 1 + 1 * δ := by
        gcongr
        · exact (b X nX _).trans hδ
        · exact (b a na _).trans_eq nU
        · exact (b X nX _).trans_eq nW
        · exact (b a na _).trans hδ
    _ = 2 * δ := by ring

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A complete set of answers to the question what the energy is. -/
structure Answers (R : κ → V →L[ℂ] V) : Prop where
  self : ∀ e v w, ⟪R e v, w⟫_ℂ = ⟪v, R e w⟫_ℂ
  sharp : ∀ e f v, R e (R f v) = if e = f then R f v else 0
  full : ∀ v, ∑ e, R e v = v

/-- Give every answer its own phase. -/
noncomputable def phases (R : κ → V →L[ℂ] V) (p : κ → ℂ) : V →L[ℂ] V := ∑ e, p e • R e

omit [DecidableEq κ] in
theorem phases_apply (R : κ → V →L[ℂ] V) (p : κ → ℂ) (v : V) : phases R p v = ∑ e, p e • R e v := by simp [phases, ContinuousLinearMap.sum_apply]

theorem phases_iso {R : κ → V →L[ℂ] V} (h : Answers R) {p : κ → ℂ} (hp : ∀ e, ‖p e‖ = 1) (v w : V) : ⟪phases R p v, phases R p w⟫_ℂ = ⟪v, w⟫_ℂ := by
  have t : ∀ e, ⟪p e • R e v, ∑ f, p f • R f w⟫_ℂ = ⟪v, R e w⟫_ℂ := fun e => by
    have pp : conj (p e) * p e = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hp]; simp
    rw [inner_sum, Finset.sum_eq_single e]
    · rw [inner_smul_left, inner_smul_right, ← mul_assoc, pp, one_mul, h.self, h.sharp, if_pos rfl]
    · intro f _ hf
      rw [inner_smul_left, inner_smul_right, h.self, h.sharp, if_neg hf.symm, inner_zero_right, mul_zero, mul_zero]
    · exact fun k => absurd (Finset.mem_univ e) k
  rw [phases_apply, phases_apply, sum_inner, Finset.sum_congr rfl fun e _ => t e, ← inner_sum, h.full]

/-- **A clock that is weighed has no part in time.** The clock can have the energies `E e`, and the hand takes the energy `ω` away. The record `R` shows the energy of the clock in every case. Then the hand of the clock agrees with nothing that leaves the clock's energy and the record alone. -/
theorem weighed {a X : V →L[ℂ] V} {Q R : κ → V →L[ℂ] V} (hQ : Answers Q) (hR : Answers R) {E : κ → ℝ} {ω : ℝ} (hω : ω ≠ 0) (lowers : ∀ e f v, Q f (a (Q e v)) ≠ 0 → E f = E e - ω)
    (QX : ∀ e v, X (Q e v) = Q e (X v)) (Ra : ∀ e v, a (R e v) = R e (a v)) (RX : ∀ e v, X (R e v) = R e (X v)) {Ψ : V} (record : ∀ e, R e Ψ = Q e Ψ) : ⟪X Ψ, a Ψ⟫_ℂ = 0 := by
  have h1 : ⟪X Ψ, a Ψ⟫_ℂ = ∑ e, ⟪X (Q e Ψ), a (Q e Ψ)⟫_ℂ := by
    have l : ∀ e, ⟪X (Q e Ψ), a (Q e Ψ)⟫_ℂ = ⟪X Ψ, R e (a Ψ)⟫_ℂ := fun e => by
      rw [← record, RX, Ra, hR.self, hR.sharp, if_pos rfl]
    rw [Finset.sum_congr rfl fun e _ => l e, ← inner_sum, hR.full]
  rw [h1]
  refine Finset.sum_eq_zero fun e _ => ?_
  have h2 : X (Q e Ψ) = Q e (X (Q e Ψ)) := by rw [QX, hQ.sharp, if_pos rfl]
  rw [h2, hQ.self]
  by_cases h : Q e (a (Q e Ψ)) = 0
  · rw [h, inner_zero_right]
  · exact absurd (lowers e e Ψ h) (by intro k; apply hω; linarith)

#print axioms lost
#print axioms phases_apply
#print axioms phases_iso
#print axioms weighed
end Recorded

#print axioms Recorded.lost
#print axioms Recorded.phases_iso
#print axioms Recorded.weighed
