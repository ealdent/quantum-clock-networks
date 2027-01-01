import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/- The rules by which waves are taken away. A state is a combination of words. A letter is a point of time together with a direction, `false` for along and `true` for across. A letter can be moved through a word from the left, and is then taken away; on the way it can swap directions with the letters it meets, and this is how the waves act on each other. -/
namespace Swaps

/-- Words: each letter has a point and a direction. -/
abbrev Word (P : Type*) := List (P × Bool)

/-- Combinations of words. -/
abbrev States (P : Type*) := Word P →₀ ℂ

variable {P : Type*}

/-- Put a letter in front. -/
noncomputable def put (l : P × Bool) : States P →ₗ[ℂ] States P := Finsupp.lmapDomain ℂ ℂ (List.cons l)

/-- The state of a single word. -/
noncomputable def word (w : Word P) : States P := Finsupp.single w 1

@[simp] theorem put_word (l : P × Bool) (w : Word P) : put l (word w) = word (l :: w) := by simp [put, word, Finsupp.mapDomain_single]

/-- Two linear maps that agree on words are equal. -/
theorem agree {M : Type*} [AddCommMonoid M] [Module ℂ M] {f g : States P →ₗ[ℂ] M} (h : ∀ w, f (word w) = g (word w)) : f = g :=
  Finsupp.lhom_ext' fun w => LinearMap.ext_ring (h w)

/-- Extend a map on words to combinations. -/
noncomputable def spread {M : Type*} [AddCommMonoid M] [Module ℂ M] (f : Word P → M) : States P →ₗ[ℂ] M := Finsupp.linearCombination ℂ f

@[simp] theorem spread_word {M : Type*} [AddCommMonoid M] [Module ℂ M] (f : Word P → M) (w : Word P) : spread f (word w) = f w := by simp [spread, word]

/-- The empty word. -/
noncomputable def bare : States P := word []

variable (v : P → ℂ)

/-- A letter with direction `b` at `y` moves through a word and is taken away at its end. -/
noncomputable def through (b : Bool) (y : ℂ) : Word P → States P
  | [] => if b then 0 else bare
  | (z, d) :: r => if b = d then put (z, d) (through b y r) + (y + v z + 1)⁻¹ • put (z, !d) (through (!b) y r) else (1 - (y + v z + 1)⁻¹) • put (z, d) (through b y r)

/-- The same for combinations. -/
noncomputable def take (b : Bool) (y : ℂ) : States P →ₗ[ℂ] States P := spread (through v b y)

@[simp] theorem take_bare (b : Bool) (y : ℂ) : take v b y bare = if b then 0 else bare := by simp [take, bare, through]

theorem take_put (b d : Bool) (y : ℂ) (z : P) (s : States P) : take v b y (put (z, d) s) = if b = d then put (z, d) (take v b y s) + (y + v z + 1)⁻¹ • put (z, !d) (take v (!b) y s) else (1 - (y + v z + 1)⁻¹) • put (z, d) (take v b y s) := by
  split_ifs with h
  · refine LinearMap.congr_fun (f := take v b y ∘ₗ put (z, d)) (g := put (z, d) ∘ₗ take v b y + (y + v z + 1)⁻¹ • (put (z, !d) ∘ₗ take v (!b) y)) (agree fun w => ?_) s
    simp [take, through, h]
  · refine LinearMap.congr_fun (f := take v b y ∘ₗ put (z, d)) (g := (1 - (y + v z + 1)⁻¹) • (put (z, d) ∘ₗ take v b y)) (agree fun w => ?_) s
    simp [take, through, h]

/-- Turn one letter from across to along, in all possible ways. -/
noncomputable def turned : Word P → States P
  | [] => 0
  | (z, d) :: r => put (z, d) (turned r) + if d then word ((z, false) :: r) else 0

/-- The same for combinations. -/
noncomputable def turn : States P →ₗ[ℂ] States P := spread turned

/-- The generator of the flow: a letter across at `z` counts `z + 1/2`, and a pair along, across can swap its directions. -/
noncomputable def flowed : Word P → States P
  | [] => 0
  | (z, d) :: r => put (z, d) (flowed r) + if d then (v z + 1 / 2) • word ((z, true) :: r) else put (z, true) (turned r)

/-- The same for combinations. -/
noncomputable def drift : States P →ₗ[ℂ] States P := spread (flowed v)

@[simp] theorem turn_bare : turn (bare : States P) = 0 := by simp [turn, bare, turned]

@[simp] theorem drift_bare : drift v bare = 0 := by simp [drift, bare, flowed]

theorem turn_along (z : P) (s : States P) : turn (put (z, false) s) = put (z, false) (turn s) := by
  refine LinearMap.congr_fun (f := turn ∘ₗ put (z, false)) (g := put (z, false) ∘ₗ turn) (agree fun w => ?_) s
  simp [turn, turned]

theorem turn_across (z : P) (s : States P) : turn (put (z, true) s) = put (z, true) (turn s) + put (z, false) s := by
  refine LinearMap.congr_fun (f := turn ∘ₗ put (z, true)) (g := put (z, true) ∘ₗ turn + put (z, false)) (agree fun w => ?_) s
  simp [turn, turned]

theorem drift_along (z : P) (s : States P) : drift v (put (z, false) s) = put (z, false) (drift v s) + put (z, true) (turn s) := by
  refine LinearMap.congr_fun (f := drift v ∘ₗ put (z, false)) (g := put (z, false) ∘ₗ drift v + put (z, true) ∘ₗ turn) (agree fun w => ?_) s
  simp [drift, flowed, turn]

theorem drift_across (z : P) (s : States P) : drift v (put (z, true) s) = put (z, true) (drift v s) + (v z + 1 / 2) • put (z, true) s := by
  refine LinearMap.congr_fun (f := drift v ∘ₗ put (z, true)) (g := put (z, true) ∘ₗ drift v + (v z + 1 / 2) • put (z, true)) (agree fun w => ?_) s
  simp [drift, flowed]

set_option linter.unusedSimpArgs false in
/-- How taking away and turning go together, on words. -/
theorem turn_word {y : ℂ} (w : Word P) : take v false y (turn (word w)) = turn (take v false y (word w)) + take v true y (word w) ∧ take v true y (turn (word w)) = turn (take v true y (word w)) := by
  induction w with
  | nil =>
    change take v false y (turn bare) = turn (take v false y bare) + take v true y bare ∧ take v true y (turn bare) = turn (take v true y bare)
    simp
  | cons l w ih =>
    obtain ⟨z, d⟩ := l
    obtain ⟨a, b⟩ := ih
    rw [← put_word]
    cases d
    · constructor
      · simp only [turn_along, turn_across, take_put, Bool.not_false, Bool.not_true, reduceIte, reduceCtorEq, map_add, map_smul, a, b]
        module
      · simp only [turn_along, take_put, Bool.not_false, Bool.not_true, reduceIte, reduceCtorEq, map_add, map_smul, a, b]
    · constructor
      · simp only [turn_along, turn_across, take_put, Bool.not_false, Bool.not_true, reduceIte, reduceCtorEq, map_add, map_smul, a, b]
        module
      · simp only [turn_along, turn_across, take_put, Bool.not_false, Bool.not_true, reduceIte, reduceCtorEq, map_add, map_smul, a, b]
        module

theorem take_turn (y : ℂ) (s : States P) : take v false y (turn s) = turn (take v false y s) + take v true y s :=
  LinearMap.congr_fun (f := take v false y ∘ₗ turn) (g := turn ∘ₗ take v false y + take v true y) (agree fun w => (turn_word v w).1) s

theorem take_turn' (y : ℂ) (s : States P) : take v true y (turn s) = turn (take v true y s) :=
  LinearMap.congr_fun (f := take v true y ∘ₗ turn) (g := turn ∘ₗ take v true y) (agree fun w => (turn_word v w).2) s

set_option linter.unusedSimpArgs false in
/-- How taking away and the flow go together, on words. -/
theorem drift_word {y : ℂ} (h : ∀ z, y + v z + 1 ≠ 0) (w : Word P) : take v false y (drift v (word w)) = drift v (take v false y (word w)) ∧
    take v true y (drift v (word w)) + (y + 1 / 2) • take v true y (word w) = drift v (take v true y (word w)) + take v false y (turn (word w)) := by
  induction w with
  | nil =>
    change take v false y (drift v bare) = drift v (take v false y bare) ∧ take v true y (drift v bare) + (y + 1 / 2) • take v true y bare = drift v (take v true y bare) + take v false y (turn bare)
    simp
  | cons l w ih =>
    obtain ⟨z, d⟩ := l
    obtain ⟨a, b⟩ := ih
    have b' := eq_sub_of_add_eq b
    have hz := h z
    rw [← put_word]
    cases d
    · constructor
      · simp only [turn_along, turn_across, drift_along, drift_across, take_put, Bool.not_false, Bool.not_true, reduceIte, reduceCtorEq, map_add, map_sub, map_smul, a, b', take_turn, take_turn']
        match_scalars <;> field_simp <;> ring_nf
      · simp only [turn_along, turn_across, drift_along, drift_across, take_put, Bool.not_false, Bool.not_true, reduceIte, reduceCtorEq, map_add, map_sub, map_smul, a, b', take_turn, take_turn']
        match_scalars <;> field_simp <;> ring_nf
    · constructor
      · simp only [turn_along, turn_across, drift_along, drift_across, take_put, Bool.not_false, Bool.not_true, reduceIte, reduceCtorEq, map_add, map_sub, map_smul, a, b', take_turn, take_turn']
        match_scalars <;> field_simp
      · simp only [turn_along, turn_across, drift_along, drift_across, take_put, Bool.not_false, Bool.not_true, reduceIte, reduceCtorEq, map_add, map_sub, map_smul, a, b', take_turn, take_turn']
        match_scalars <;> field_simp <;> ring_nf

theorem take_drift {y : ℂ} (h : ∀ z, y + v z + 1 ≠ 0) (s : States P) : take v false y (drift v s) = drift v (take v false y s) :=
  LinearMap.congr_fun (f := take v false y ∘ₗ drift v) (g := drift v ∘ₗ take v false y) (agree fun w => (drift_word v h w).1) s

theorem take_drift' {y : ℂ} (h : ∀ z, y + v z + 1 ≠ 0) (s : States P) : take v true y (drift v s) + (y + 1 / 2) • take v true y s = drift v (take v true y s) + take v false y (turn s) :=
  LinearMap.congr_fun (f := take v true y ∘ₗ drift v + (y + 1 / 2) • take v true y) (g := drift v ∘ₗ take v true y + take v false y ∘ₗ turn) (agree fun w => (drift_word v h w).2) s

/-- The number of letters across. -/
def across : Word P → ℕ
  | [] => 0
  | (_, d) :: r => across r + if d then 1 else 0

/-- What a letter leaves behind when it is taken away: words at the same points, with one letter across fewer if it was across itself. -/
theorem leaves {M : Type*} [AddCommMonoid M] [Module ℂ M] (y : ℂ) (w : Word P) : ∀ (b : Bool) (f g : States P →ₗ[ℂ] M),
    (∀ w', w'.map Prod.fst = w.map Prod.fst → across w' + (if b then 1 else 0) = across w → f (word w') = g (word w')) → f (take v b y (word w)) = g (take v b y (word w)) := by
  induction w with
  | nil =>
    intro b f g h
    change f (take v b y bare) = g (take v b y bare)
    rw [take_bare]
    cases b
    · exact h [] rfl rfl
    · simp
  | cons l r ih =>
    obtain ⟨z, d⟩ := l
    intro b f g h
    have step : ∀ b' d' : Bool, (if d' then 1 else 0) + (if b then 1 else 0) = (if d then 1 else 0) + (if b' then 1 else 0) → f (put (z, d') (take v b' y (word r))) = g (put (z, d') (take v b' y (word r))) := fun b' d' e =>
      ih b' (f ∘ₗ put (z, d')) (g ∘ₗ put (z, d')) fun w' p q => by
        simp only [LinearMap.comp_apply, put_word]
        refine h _ (by simp [p]) ?_
        simp only [across]
        omega
    rw [← put_word, take_put]
    split_ifs with e
    · subst e
      rw [map_add, map_add, map_smul, map_smul, step b b rfl, step (!b) (!b) (by cases b <;> rfl)]
    · rw [map_smul, map_smul, step b d rfl]

#print axioms put_word
#print axioms agree
#print axioms spread_word
#print axioms take_bare
#print axioms take_put
#print axioms turn_bare
#print axioms drift_bare
#print axioms turn_along
#print axioms turn_across
#print axioms drift_along
#print axioms drift_across
#print axioms turn_word
#print axioms take_turn
#print axioms take_turn'
#print axioms drift_word
#print axioms take_drift
#print axioms take_drift'
#print axioms leaves
end Swaps
