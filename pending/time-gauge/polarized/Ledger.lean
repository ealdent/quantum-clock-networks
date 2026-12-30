import Swaps
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.LinearCombination

/- The overlap of two states. The letters of the one are taken away from the other, one after the other. The overlap is the same both ways, it vanishes between states with different numbers of letters across, and it obeys a balance: what the flow adds to it is itself an overlap, of states with one letter across fewer. -/
namespace Ledger
open Swaps

variable {P : Type*} (v : P → ℂ)

/-- What is left at the end counts one if it is along everywhere. -/
def cleared : Word P → ℂ
  | [] => 1
  | (_, d) :: r => if d then 0 else cleared r

/-- The same for combinations. -/
noncomputable def clear : States P →ₗ[ℂ] ℂ := spread cleared

@[simp] theorem clear_bare : clear (bare : States P) = 1 := by simp [clear, bare, cleared]

theorem clear_put (z : P) (d : Bool) (s : States P) : clear (put (z, d) s) = if d then 0 else clear s := by
  cases d
  · exact LinearMap.congr_fun (f := clear ∘ₗ put (z, false)) (g := clear) (agree fun w => by simp [clear, cleared]) s
  · exact LinearMap.congr_fun (f := clear ∘ₗ put (z, true)) (g := 0) (agree fun w => by simp [clear, cleared]) s

/-- The letters of a word are taken away from a state. -/
noncomputable def strip : Word P → (States P →ₗ[ℂ] ℂ)
  | [] => clear
  | (y, b) :: u => strip u ∘ₗ take v b (v y)

/-- The overlap, linear in both states. -/
noncomputable def pair : States P →ₗ[ℂ] States P →ₗ[ℂ] ℂ := spread (strip v)

theorem pair_bare (s : States P) : pair v bare s = clear s := by simp [pair, bare, strip]

theorem pair_put (y : P) (b : Bool) (s t : States P) : pair v (put (y, b) s) t = pair v s (take v b (v y) t) :=
  LinearMap.congr_fun (f := (pair v).flip t ∘ₗ put (y, b)) (g := (pair v).flip (take v b (v y) t)) (agree fun w => by simp [pair, strip]) s

theorem clear_drift (s : States P) : clear (drift v s) = 0 := by
  refine LinearMap.congr_fun (f := clear ∘ₗ drift v) (g := 0) (agree fun w => ?_) s
  induction w with
  | nil => exact (congrArg clear (drift_bare v)).trans (map_zero _)
  | cons l r ih =>
    obtain ⟨z, d⟩ := l
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at ih ⊢
    rw [← put_word]
    cases d
    · simp [drift_along, clear_put, ih, -put_word]
    · simp [drift_across, clear_put, -put_word]

/-- **The balance.** What the flow adds to an overlap is the overlap of the turned states. -/
theorem balance (h : ∀ y z, v y + v z + 1 ≠ 0) (s t : States P) : pair v (drift v s) t + pair v s (drift v t) = pair v (turn s) (turn t) := by
  suffices ∀ (u : Word P) (t : States P), pair v (drift v (word u)) t + pair v (word u) (drift v t) = pair v (turn (word u)) (turn t) from
    LinearMap.congr_fun (f := (pair v).flip t ∘ₗ drift v + (pair v).flip (drift v t)) (g := (pair v).flip (turn t) ∘ₗ turn) (agree fun u => this u t) s
  intro u
  induction u with
  | nil =>
    intro t
    change pair v (drift v bare) t + pair v bare (drift v t) = pair v (turn bare) (turn t)
    simp [pair_bare, clear_drift]
  | cons l u ih =>
    obtain ⟨y, b⟩ := l
    intro t
    rw [← put_word]
    cases b
    · rw [drift_along, turn_along, map_add, LinearMap.add_apply, pair_put, pair_put, pair_put, pair_put, take_drift v (h y), take_turn, map_add, ← ih]
      ring
    · have k := congrArg (pair v (word u)) (take_drift' v (h y) t)
      rw [map_add, map_add, map_smul, smul_eq_mul] at k
      rw [drift_across, turn_across, map_add, map_add, map_smul, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, pair_put, pair_put, pair_put, pair_put, take_turn', pair_put, ← ih]
      linear_combination k

/-- States with different numbers of letters across have no overlap. -/
theorem apart (u : Word P) : ∀ w : Word P, across u ≠ across w → pair v (word u) (word w) = 0 := by
  induction u with
  | nil =>
    intro w h
    change pair v bare (word w) = 0
    rw [pair_bare]
    have : ∀ w : Word P, 0 ≠ across w → cleared w = 0 := fun w => by
      induction w with
      | nil => exact fun h => absurd rfl h
      | cons l r ih =>
        obtain ⟨z, d⟩ := l
        cases d
        · simpa [across, cleared] using ih
        · simp [cleared]
    simpa [clear] using this w h
  | cons l u ih =>
    obtain ⟨y, b⟩ := l
    intro w h
    rw [← put_word, pair_put]
    exact leaves v (v y) w b (pair v (word u)) 0 fun w' _ q => ih w' fun e => h (by simp only [across]; omega)

/-- **The overlap is the same both ways.** -/
theorem both (u w : Word P) : pair v (word u) (word w) = pair v (word w) (word u) := by
  suffices ∀ n, ∀ u w : Word P, u.length + w.length = n → pair v (word u) (word w) = pair v (word w) (word u) from this _ u w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u w len
    have empty : ∀ w : Word P, pair v bare (word w) = pair v (word w) bare := fun w => by
      induction w with
      | nil => rfl
      | cons l r ih' =>
        obtain ⟨z, d⟩ := l
        rw [← put_word, pair_put, pair_bare, clear_put, take_bare]
        cases d
        · simpa [pair_bare] using ih'
        · simp
    match u, w with
    | [], w => exact empty w
    | u, [] => exact (empty u).symm
    | (y, b) :: u, (z, d) :: w =>
      simp only [List.length_cons] at len
      have key : ∀ b' d' : Bool, pair v (word u) (put (z, d') (take v b' (v y) (word w))) = pair v (word w) (put (y, b') (take v d' (v z) (word u))) := fun b' d' => by
        have one : pair v (word u) (put (z, d') (take v b' (v y) (word w))) = pair v (take v b' (v y) (word w)) (take v d' (v z) (word u)) := by
          refine leaves v (v y) w b' (pair v (word u) ∘ₗ put (z, d')) ((pair v).flip (take v d' (v z) (word u))) fun w' p _ => ?_
          have l' : w'.length = w.length := by simpa using congrArg List.length p
          rw [LinearMap.comp_apply, LinearMap.flip_apply, put_word, ih _ (by simp only [List.length_cons, l']; omega) u _ rfl, ← put_word, pair_put]
        have two : pair v (word w) (put (y, b') (take v d' (v z) (word u))) = pair v (take v d' (v z) (word u)) (take v b' (v y) (word w)) := by
          refine leaves v (v z) u d' (pair v (word w) ∘ₗ put (y, b')) ((pair v).flip (take v b' (v y) (word w))) fun u' p _ => ?_
          have l' : u'.length = u.length := by simpa using congrArg List.length p
          rw [LinearMap.comp_apply, LinearMap.flip_apply, put_word, ih _ (by simp only [List.length_cons, l']; omega) w _ rfl, ← put_word, pair_put]
        have three : pair v (take v b' (v y) (word w)) (take v d' (v z) (word u)) = pair v (take v d' (v z) (word u)) (take v b' (v y) (word w)) := by
          refine leaves v (v y) w b' ((pair v).flip (take v d' (v z) (word u))) (pair v (take v d' (v z) (word u))) fun w' p _ => ?_
          refine leaves v (v z) u d' (pair v (word w')) ((pair v).flip (word w')) fun u' q _ => ?_
          have l' : w'.length = w.length := by simpa using congrArg List.length p
          have l'' : u'.length = u.length := by simpa using congrArg List.length q
          exact ih _ (by omega) w' u' rfl
        rw [one, two, three]
      rw [← put_word, ← put_word, pair_put, pair_put, take_put, take_put, add_comm (v z)]
      by_cases e : b = d
      · subst e
        rw [if_pos rfl, if_pos rfl, map_add, map_add, map_smul, map_smul, key, key]
      · rw [if_neg e, if_neg (Ne.symm e), map_smul, map_smul, key]

#print axioms clear_bare
#print axioms clear_put
#print axioms pair_bare
#print axioms pair_put
#print axioms clear_drift
#print axioms balance
#print axioms apart
#print axioms both
end Ledger
