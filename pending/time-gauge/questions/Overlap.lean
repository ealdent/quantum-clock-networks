import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/- A clock whose readings may overlap. `R` is the set of readings. The joint space `J` holds the states of the clock and the rest of the universe together. `put r u` is the joint state in which the
   clock stands at the reading `r` and the rest is in the state `u`. `get r Ψ` is the state of the rest when the clock is found at `r`. The number `ov r r'` says how much two readings overlap. -/
namespace Overlap

variable {F R J S : Type*} [Field F] [AddCommGroup J] [Module F J] [AddCommGroup S] [Module F S]

structure Dial (F R J S : Type*) [Field F] [AddCommGroup J] [Module F J] [AddCommGroup S] [Module F S] where
  put : R → S →ₗ[F] J
  get : R → J →ₗ[F] S
  ov : R → R → F
  meet : ∀ r r' u, get r (put r' u) = ov r r' • u
  /-- No reading is the zero vector. -/
  real : ∀ r, ov r r ≠ 0

/-- The question whether the clock reads `r`. -/
def Dial.reads (D : Dial F R J S) (r : R) : J →ₗ[F] J := D.put r ∘ₗ D.get r

/-- A change of description that keeps every reading of the clock. Nothing else is asked of it. -/
def Dial.Keeps (D : Dial F R J S) (W : J →ₗ[F] J) : Prop := ∀ r Ψ, W (D.reads r Ψ) = D.reads r (W Ψ)

/-- What the change of description does to the rest of the universe at the reading `r`. -/
noncomputable def Dial.at (D : Dial F R J S) (W : J →ₗ[F] J) (r : R) : S →ₗ[F] S := (D.ov r r)⁻¹ • (D.get r ∘ₗ W ∘ₗ D.put r)

variable {D : Dial F R J S} {W : J →ₗ[F] J}

theorem put_inj (D : Dial F R J S) (r : R) {u v : S} (h : D.put r u = D.put r v) : u = v := by
  have := congrArg (D.get r) h
  rw [D.meet, D.meet] at this
  have k := congrArg ((D.ov r r)⁻¹ • ·) this
  simpa [smul_smul, inv_mul_cancel₀ (D.real r)] using k

/-- At each reading the change of description acts on the rest alone. -/
theorem on_put (h : D.Keeps W) (r : R) (u : S) : W (D.put r u) = D.put r (D.at W r u) := by
  have k := h r (D.put r u)
  simp only [Dial.reads, LinearMap.comp_apply, D.meet, map_smul] at k
  have k' := congrArg ((D.ov r r)⁻¹ • ·) k
  simp only [smul_smul, inv_mul_cancel₀ (D.real r), one_smul] at k'
  rw [k']; simp [Dial.at]

/-- The state of the rest at the reading `r` changes by this map and by nothing else. -/
theorem on_get (h : D.Keeps W) (r : R) (Ψ : J) : D.get r (W Ψ) = D.at W r (D.get r Ψ) := by
  have k := h r Ψ
  simp only [Dial.reads, LinearMap.comp_apply] at k
  rw [on_put h] at k
  exact (put_inj D r k).symm

/-- **Two readings that overlap must be treated alike.** -/
theorem alike (h : D.Keeps W) {r r' : R} (o : D.ov r r' ≠ 0) : D.at W r = D.at W r' := by
  ext u
  have a := on_get h r (D.put r' u)
  rw [on_put h, D.meet, D.meet, map_smul] at a
  have k := congrArg ((D.ov r r')⁻¹ • ·) a
  simpa [smul_smul, inv_mul_cancel₀ o] using k.symm

/-- Two readings are linked if a chain of readings leads from one to the other and each overlaps the next. -/
def Dial.Linked (D : Dial F R J S) : R → R → Prop := Relation.ReflTransGen fun r r' => D.ov r r' ≠ 0

theorem linked_alike (h : D.Keeps W) {r r' : R} (l : D.Linked r r') : D.at W r = D.at W r' := by
  induction l with
  | refl => rfl
  | tail _ o ih => exact ih.trans (alike h o)

/-- **A clock with overlapping readings fixes the history.** A change of description that keeps the readings does the same to the rest of the universe at every reading. So it is a change of basis
    that has nothing to do with the clock. No energy, no constraint and no division of the rest is needed. -/
theorem one_frame (h : D.Keeps W) (all : ∀ r r', D.Linked r r') [Nonempty R] : ∃ U : S →ₗ[F] S, (∀ r u, W (D.put r u) = D.put r (U u)) ∧ ∀ r Ψ, D.get r (W Ψ) = U (D.get r Ψ) := by
  obtain ⟨r₀⟩ := ‹Nonempty R›
  exact ⟨D.at W r₀, fun r u => by rw [on_put h, linked_alike h (all r₀ r)], fun r Ψ => by rw [on_get h, linked_alike h (all r₀ r)]⟩

/-- **Change is a fact.** If the state of the rest is not the same at two readings, it is not the same in any other description that keeps the readings and loses nothing. -/
theorem change_stays (h : D.Keeps W) (all : ∀ r r', D.Linked r r') (inj : Function.Injective W) (Ψ : J) (r r' : R) : D.get r (W Ψ) = D.get r' (W Ψ) ↔ D.get r Ψ = D.get r' Ψ := by
  haveI : Nonempty R := ⟨r⟩
  obtain ⟨U, a, b⟩ := one_frame h all
  have U1 : Function.Injective U := fun u v e => put_inj D r (inj (by rw [a, a, e]))
  rw [b, b]; exact U1.eq_iff

/-- The same with a number in front of the state, which has no meaning in quantum mechanics. -/
theorem change_stays_from (h : D.Keeps W) (all : ∀ r r', D.Linked r r') (inj : Function.Injective W) (Ψ : J) (r r' : R) :
    (∃ z : F, D.get r (W Ψ) = z • D.get r' (W Ψ)) ↔ ∃ z : F, D.get r Ψ = z • D.get r' Ψ := by
  haveI : Nonempty R := ⟨r⟩
  obtain ⟨U, a, b⟩ := one_frame h all
  have U1 : Function.Injective U := fun u v e => put_inj D r (inj (by rw [a, a, e]))
  simp only [b, ← map_smul]; exact exists_congr fun z => U1.eq_iff

/-- **The law is fixed.** If the state of the rest moves by `T` from the reading `r` to the reading `r'` in the first description and by `T'` in the second, then `T'` is `T` in another basis. -/
theorem law_stays (h : D.Keeps W) (all : ∀ r r', D.Linked r r') [Nonempty R] : ∃ U : S →ₗ[F] S, ∀ (P : Set J) (r r' : R) (T T' : S →ₗ[F] S), (∀ Ψ ∈ P, D.get r' Ψ = T (D.get r Ψ)) → (∀ Ψ ∈ P, D.get r' (W Ψ) = T' (D.get r (W Ψ))) →
    ∀ Ψ ∈ P, T' (U (D.get r Ψ)) = U (T (D.get r Ψ)) := by
  obtain ⟨U, -, b⟩ := one_frame h all
  exact ⟨U, fun P r r' T T' t t' Ψ hΨ => by rw [← b, ← t' Ψ hΨ, b, t Ψ hΨ]⟩

/-- **The exception.** If no two different readings overlap, and the clock has no states beyond its readings, any map may be chosen at each reading. That is the case of a sharp dial, and the freedom that an ideal clock has. -/
theorem sharp [Fintype R] [DecidableEq R] (o : ∀ r r', r ≠ r' → D.ov r r' = 0) (one : ∀ r, D.ov r r = 1) (g : R → S →ₗ[F] S) :
    D.Keeps (∑ r, D.put r ∘ₗ g r ∘ₗ D.get r) ∧ ∀ r Ψ, D.get r ((∑ r, D.put r ∘ₗ g r ∘ₗ D.get r) Ψ) = g r (D.get r Ψ) := by
  have k : ∀ r Ψ, D.get r ((∑ r, D.put r ∘ₗ g r ∘ₗ D.get r) Ψ) = g r (D.get r Ψ) := fun r Ψ => by
    rw [LinearMap.sum_apply, map_sum, Finset.sum_eq_single r]
    · simp [D.meet, one]
    · intro b _ hb; simp [D.meet, o r b hb.symm]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  refine ⟨fun r Ψ => ?_, k⟩
  simp only [Dial.reads, LinearMap.comp_apply]
  rw [k, LinearMap.sum_apply, Finset.sum_eq_single r]
  · simp [D.meet, one]
  · intro b _ hb; simp [D.meet, o b r hb]
  · intro hr; exact absurd (Finset.mem_univ r) hr

open TensorProduct in
/-- The usual case. `C` is the space of the clock, `c r` is the state of the clock at the reading `r`, and `m r` measures how much of it is in a state. -/
noncomputable def usual {C : Type*} [AddCommGroup C] [Module F C] (c : R → C) (m : R → C →ₗ[F] F) (nz : ∀ r, m r (c r) ≠ 0) : Dial F R (C ⊗[F] S) S where
  put r := TensorProduct.mk F C S (c r)
  get r := TensorProduct.lift (LinearMap.lsmul F S ∘ₗ m r)
  ov r r' := m r (c r')
  meet r r' u := by simp
  real := nz

#print axioms alike
#print axioms one_frame
#print axioms change_stays
#print axioms change_stays_from
#print axioms law_stays
#print axioms sharp
end Overlap
