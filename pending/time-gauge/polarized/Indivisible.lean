import Glide
import Symmetric

/- **The theory is one whole.** A state that looks empty to all operators is a multiple of the vacuum. So a map that commutes with all operators is a number. -/
namespace Indivisible
open Swaps Mirror Weave Entries Relations Conjugate Shift Symmetric Glide

/-- **Only the vacuum looks empty.** -/
theorem looks_empty {q : State} (h : ∀ (a b : Bool) (y : Right), lower a b y q = if a = b then q else 0) : q = product vac q • vac := known fun p => by
  obtain ⟨s, rfl⟩ := state_surjective p
  rw [map_smul, smul_eq_mul]
  induction s using every with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy]
    ring
  | mul a x hx =>
    simp only [map_smul, LinearMap.smul_apply, hx, smul_eq_mul]
    ring
  | one w =>
    induction w with
    | nil =>
      have v : product (state (word [])) vac = 1 := by
        change product vac vac = 1
        rw [vac, product_state, meet_bare, close_bare]
      rw [v, mul_one]
      rfl
    | cons l r ih =>
      obtain ⟨⟨z, a⟩, b⟩ := l
      rw [← put_word, ← entry_state, product_entry, product_entry, h, lower_vac]
      split_ifs
      · exact ih
      · rw [map_zero, mul_zero]

/-- **A map that commutes with all operators of the theory is a number.** -/
theorem number (C : Waves →ₗ[ℂ] Waves) (up : ∀ a b z q, C (create a b z q) = create a b z (C q)) (down : ∀ a b y q, C (remove a b y q) = remove a b y (C q)) : ∃ c : ℂ, ∀ q, C q = c • q := by
  let D : State →ₗ[ℂ] State := C
  have up' : ∀ a b z q, D (entry a b z q) = entry a b z (D q) := up
  have down' : ∀ a b y q, D (lower a b y q) = lower a b y (D q) := down
  have v := looks_empty (q := D vac) fun a b y => by
    rw [← down', lower_vac]
    split_ifs
    · rfl
    · exact map_zero _
  have all : ∀ q : State, D q = product vac (D vac) • q := fun q => by
    obtain ⟨s, rfl⟩ := state_surjective q
    induction s using every with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
    | mul a x hx => rw [map_smul, map_smul, hx, smul_comm]
    | one w =>
      induction w with
      | nil => exact v
      | cons l r ih =>
        obtain ⟨⟨z, a⟩, b⟩ := l
        rw [← put_word, ← entry_state, up', ih, map_smul]
  exact ⟨_, all⟩

#print axioms looks_empty
#print axioms number
end Indivisible
