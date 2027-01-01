import Overlap

/- The readings of the clock are given as questions about the whole universe, and nothing else is given. So it is open which part of the universe is the clock and which part is the rest. -/
namespace Division
open Overlap

variable {F R J S S' : Type*} [Field F] [AddCommGroup J] [Module F J] [AddCommGroup S] [Module F S] [AddCommGroup S'] [Module F S']

/-- Two divisions of the same universe into a clock and a rest. In both of them the clock asks the same questions. -/
def Agree (D : Dial F R J S) (D' : Dial F R J S') : Prop := ∀ r Ψ, D.reads r Ψ = D'.reads r Ψ

/-- From the rest in the first division to the rest in the second, at the reading `r`. -/
def over (D : Dial F R J S) (D' : Dial F R J S') (r : R) : S →ₗ[F] S' := D'.get r ∘ₗ D.put r

variable {D : Dial F R J S} {D' : Dial F R J S'}

theorem get_over (h : Agree D D') (r : R) (Ψ : J) : D'.ov r r • D'.get r Ψ = over D D' r (D.get r Ψ) := by
  have := congrArg (D'.get r) (h r Ψ)
  simp only [Dial.reads, LinearMap.comp_apply, D'.meet] at this
  exact this.symm

theorem put_over (h : Agree D D') (r : R) (u : S) : D.ov r r • D.put r u = D'.put r (over D D' r u) := by
  have := h r (D.put r u)
  simp only [Dial.reads, LinearMap.comp_apply, D.meet, map_smul] at this
  exact this

theorem over_back (h : Agree D D') (r : R) (u : S) : over D' D r (over D D' r u) = (D.ov r r * D.ov r r) • u := by
  have := h r (D.put r u)
  simp only [Dial.reads, LinearMap.comp_apply] at this
  simp only [over, LinearMap.comp_apply]
  rw [← this, D.meet, D.meet, smul_smul]

theorem Agree.symm (h : Agree D D') : Agree D' D := fun r Ψ => (h r Ψ).symm

theorem over_bijective (h : Agree D D') (r : R) : Function.Bijective (over D D' r) := by
  constructor
  · intro u v e
    have := congrArg (over D' D r) e
    rw [over_back h, over_back h] at this
    have k := congrArg ((D.ov r r * D.ov r r)⁻¹ • ·) this
    simpa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (D.real r) (D.real r)), -mul_inv_rev] using k
  · intro w
    refine ⟨(D'.ov r r * D'.ov r r)⁻¹ • over D' D r w, ?_⟩
    rw [map_smul, over_back h.symm, smul_smul, inv_mul_cancel₀ (mul_ne_zero (D'.real r) (D'.real r)), one_smul]

/-- Readings that overlap see the same rest, up to a number. -/
theorem step (h : Agree D D') {r r' : R} (o : D.ov r r' ≠ 0) : ∃ z : F, z ≠ 0 ∧ over D D' r' = z • over D D' r := by
  have key : ∀ u, (D'.ov r r * D'.ov r r') • over D D' r' u = (D.ov r' r' * D.ov r r') • over D D' r u := fun u => by
    have a := congrArg (D'.get r) (put_over h r' u)
    rw [map_smul, D'.meet] at a
    have b := get_over h r (D.put r' u)
    rw [D.meet, map_smul] at b
    rw [mul_smul, ← a, smul_comm, b, ← mul_smul]
  by_cases t : ∀ u : S, u = 0
  · exact ⟨1, one_ne_zero, LinearMap.ext fun u => by rw [t u]; simp⟩
  · push_neg at t
    obtain ⟨u, u0⟩ := t
    have c0 : D.ov r' r' * D.ov r r' ≠ 0 := mul_ne_zero (D.real r') o
    have d0 : D'.ov r r * D'.ov r r' ≠ 0 := fun e => by
      have k := key u
      rw [e, zero_smul] at k
      have := (smul_eq_zero.mp k.symm).resolve_left c0
      exact u0 ((over_bijective h r).1 (by rw [this, map_zero]))
    refine ⟨(D'.ov r r * D'.ov r r')⁻¹ * (D.ov r' r' * D.ov r r'), mul_ne_zero (inv_ne_zero d0) c0, LinearMap.ext fun u => ?_⟩
    rw [LinearMap.smul_apply, mul_smul, ← key u, smul_smul, inv_mul_cancel₀ d0, one_smul]

theorem linked_step (h : Agree D D') {r r' : R} (l : D.Linked r r') : ∃ z : F, z ≠ 0 ∧ over D D' r' = z • over D D' r := by
  induction l with
  | refl => exact ⟨1, one_ne_zero, by simp⟩
  | tail _ o ih =>
    obtain ⟨z, z0, e⟩ := ih
    obtain ⟨y, y0, k⟩ := step h o
    exact ⟨y * z, mul_ne_zero y0 z0, by rw [k, e, smul_smul]⟩

/-- **Linked questions fix the clock, the rest and the history.** Let two divisions of the universe into a clock and a rest agree on the questions that the clock asks. If the readings are linked, there is one
    invertible map `U` from the first rest to the second, the same at every reading, that carries the history of every state of the universe to its history in the other division. At each reading there may be a
    number in front, which has no meaning. -/
theorem one_division (h : Agree D D') (all : ∀ r r', D.Linked r r') [Nonempty R] : ∃ (U : S ≃ₗ[F] S') (z : R → F), (∀ r, z r ≠ 0) ∧ ∀ r Ψ, D'.get r Ψ = z r • U (D.get r Ψ) := by
  obtain ⟨r₀⟩ := ‹Nonempty R›
  choose y y0 e using fun r => linked_step h (all r₀ r)
  refine ⟨LinearEquiv.ofBijective _ (over_bijective h r₀), fun r => (D'.ov r r)⁻¹ * y r, fun r => mul_ne_zero (inv_ne_zero (D'.real r)) (y0 r), fun r Ψ => ?_⟩
  have a := get_over h r Ψ
  rw [e r, LinearMap.smul_apply] at a
  rw [LinearEquiv.ofBijective_apply, mul_smul, ← a, smul_smul, inv_mul_cancel₀ (D'.real r), one_smul]

/-- So whether the rest changes between two readings is the same in all divisions. -/
theorem change (h : Agree D D') (all : ∀ r r', D.Linked r r') (Ψ : J) (r r' : R) : (∃ x : F, x ≠ 0 ∧ D'.get r Ψ = x • D'.get r' Ψ) ↔ ∃ x : F, x ≠ 0 ∧ D.get r Ψ = x • D.get r' Ψ := by
  haveI : Nonempty R := ⟨r⟩
  obtain ⟨U, z, z0, e⟩ := one_division h all
  constructor
  · rintro ⟨x, x0, k⟩
    rw [e, e, smul_smul] at k
    refine ⟨(z r)⁻¹ * (x * z r'), mul_ne_zero (inv_ne_zero (z0 r)) (mul_ne_zero x0 (z0 r')), U.injective ?_⟩
    rw [map_smul, mul_smul, ← k, smul_smul, inv_mul_cancel₀ (z0 r), one_smul]
  · rintro ⟨x, x0, k⟩
    refine ⟨z r * x * (z r')⁻¹, mul_ne_zero (mul_ne_zero (z0 r) x0) (inv_ne_zero (z0 r')), ?_⟩
    rw [e, e, k, map_smul, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ (z0 r'), mul_one]

#print axioms over_bijective
#print axioms step
#print axioms one_division
#print axioms change
end Division
