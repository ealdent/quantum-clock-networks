import Weave

/- The theory with both polarizations. A letter is a point `z` to the right of `1/2` with two directions `a` and `b`, and stands for the entry `T^{ab}(z)` of a two by two matrix of operators. Taking a letter away follows the exchange rule of Korotkin and Samtleben, with the factor that makes the determinant one. -/
namespace Entries
open Swaps Mirror Weave
open scoped ComplexConjugate

/-- A place in a script: a point and a first direction. The second direction makes it a letter. -/
abbrev Place := Right × Bool

/-- States of the theory: combinations of scripts. -/
abbrev Acts := States Place

/-- A letter with directions `a`, `b` at `y` moves through a script and is taken away at its end. With `s = y + z` the rule is
`T₋^{ab}(y) T^{cd}(z) = [s (s - 1) T^{cd} T₋^{ab} + s T^{ad} T₋^{cb} + δ^{bd} Σ_m ((s - 1) T^{cm} T₋^{am} + T^{am} T₋^{cm})] / (s² - 1)`. -/
noncomputable def pass (a b : Bool) (y : ℂ) : Word Place → Acts
  | [] => if a = b then bare else 0
  | ((z, c), d) :: r => ((y + z.1) ^ 2 - 1)⁻¹ • (((y + z.1) * (y + z.1 - 1)) • put ((z, c), d) (pass a b y r) + (y + z.1) • put ((z, a), d) (pass c b y r)
      + if b = d then ∑ m, ((y + z.1 - 1) • put ((z, c), m) (pass a m y r) + put ((z, a), m) (pass c m y r)) else 0)

/-- The same for combinations. -/
noncomputable def wipe (a b : Bool) (y : ℂ) : Acts →ₗ[ℂ] Acts := spread (pass a b y)

@[simp] theorem wipe_bare (a b : Bool) (y : ℂ) : wipe a b y bare = if a = b then bare else 0 := by simp [wipe, bare, pass]

/-- The exchange rule. -/
theorem wipe_put (a b c d : Bool) (y : ℂ) (z : Right) (s : Acts) : wipe a b y (put ((z, c), d) s) = ((y + z.1) ^ 2 - 1)⁻¹ • (((y + z.1) * (y + z.1 - 1)) • put ((z, c), d) (wipe a b y s) + (y + z.1) • put ((z, a), d) (wipe c b y s)
    + if b = d then ∑ m, ((y + z.1 - 1) • put ((z, c), m) (wipe a m y s) + put ((z, a), m) (wipe c m y s)) else 0) := by
  induction s using every with
  | zero => simp
  | add x x' hx hx' =>
    simp only [map_add, hx, hx', ← smul_add]
    congr 1
    split_ifs
    · simp only [Fintype.sum_bool]
      module
    · module
  | mul k x hx =>
    simp only [map_smul, hx]
    split_ifs
    · simp only [Fintype.sum_bool]
      module
    · module
  | one w => simp [wipe, pass]

/-- What is left at the end counts one if both directions agree in every letter. -/
def ends : Word Place → ℂ
  | [] => 1
  | ((_, c), d) :: r => if c = d then ends r else 0

/-- The same for combinations. -/
noncomputable def close : Acts →ₗ[ℂ] ℂ := spread ends

@[simp] theorem close_bare : close bare = 1 := by simp [close, bare, ends]

theorem close_put (z : Right) (c d : Bool) (s : Acts) : close (put ((z, c), d) s) = if c = d then close s else 0 := by
  induction s using every with
  | zero => simp
  | add x x' hx hx' => split_ifs at * <;> simp_all
  | mul k x hx => split_ifs at * <;> simp_all
  | one w => simp [close, ends]

/-- The letters of a script are taken away from a state. -/
noncomputable def undo : Word Place → (Acts →ₗ[ℂ] ℂ)
  | [] => close
  | ((y, a), b) :: u => undo u ∘ₗ wipe a b y.1

/-- The overlap, linear in both states. -/
noncomputable def meet : Acts →ₗ[ℂ] Acts →ₗ[ℂ] ℂ := spread undo

theorem meet_bare (s : Acts) : meet bare s = close s := by simp [meet, bare, undo]

theorem meet_put (y : Right) (a b : Bool) (s t : Acts) : meet (put ((y, a), b) s) t = meet s (wipe a b y.1 t) :=
  LinearMap.congr_fun (f := meet.flip t ∘ₗ put ((y, a), b)) (g := meet.flip (wipe a b y.1 t)) (agree fun w => by simp [meet, undo]) s

/-- What a letter leaves behind has as many letters as before. -/
theorem keeps {M : Type*} [AddCommGroup M] [Module ℂ M] (y : ℂ) (w : Word Place) : ∀ (a b : Bool) (f g : Acts →ₗ[ℂ] M),
    (∀ w' : Word Place, w'.length = w.length → f (word w') = g (word w')) → f (wipe a b y (word w)) = g (wipe a b y (word w)) := by
  induction w with
  | nil =>
    intro a b f g h
    change f (wipe a b y bare) = g (wipe a b y bare)
    rw [wipe_bare]
    split_ifs
    · exact h [] rfl
    · simp
  | cons l r ih =>
    obtain ⟨⟨z, c⟩, d⟩ := l
    intro a b f g h
    have step : ∀ a' b' c' d' : Bool, f (put ((z, c'), d') (wipe a' b' y (word r))) = g (put ((z, c'), d') (wipe a' b' y (word r))) := fun a' b' c' d' =>
      ih a' b' (f ∘ₗ put ((z, c'), d')) (g ∘ₗ put ((z, c'), d')) fun w' p => by
        simp only [LinearMap.comp_apply, put_word]
        exact h _ (by simp [p])
    rw [← put_word, wipe_put]
    split_ifs
    · simp only [Fintype.sum_bool, map_add, map_smul, step]
    · simp only [map_add, map_smul, map_zero, step]

/-- **The overlap is the same both ways.** -/
theorem meet_word (u w : Word Place) : meet (word u) (word w) = meet (word w) (word u) := by
  suffices ∀ n, ∀ u w : Word Place, u.length + w.length = n → meet (word u) (word w) = meet (word w) (word u) from this _ u w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u w len
    have empty : ∀ w : Word Place, meet bare (word w) = meet (word w) bare := fun w => by
      induction w with
      | nil => rfl
      | cons l r ih' =>
        obtain ⟨⟨z, c⟩, d⟩ := l
        rw [← put_word, meet_put, meet_bare, close_put, wipe_bare]
        split_ifs
        · simpa [meet_bare] using ih'
        · simp
    match u, w with
    | [], w => exact empty w
    | u, [] => exact (empty u).symm
    | ((y, a), b) :: u, ((z, c), d) :: w =>
      simp only [List.length_cons] at len
      have key : ∀ a' b' c' d' : Bool, meet (word u) (put ((z, c'), d') (wipe a' b' y.1 (word w))) = meet (word w) (put ((y, a'), b') (wipe c' d' z.1 (word u))) := fun a' b' c' d' => by
        have one : meet (word u) (put ((z, c'), d') (wipe a' b' y.1 (word w))) = meet (wipe a' b' y.1 (word w)) (wipe c' d' z.1 (word u)) := by
          refine keeps y.1 w a' b' (meet (word u) ∘ₗ put ((z, c'), d')) (meet.flip (wipe c' d' z.1 (word u))) fun w' p => ?_
          rw [LinearMap.comp_apply, LinearMap.flip_apply, put_word, ih _ (by simp only [List.length_cons, p]; omega) u _ rfl, ← put_word, meet_put]
        have two : meet (word w) (put ((y, a'), b') (wipe c' d' z.1 (word u))) = meet (wipe c' d' z.1 (word u)) (wipe a' b' y.1 (word w)) := by
          refine keeps z.1 u c' d' (meet (word w) ∘ₗ put ((y, a'), b')) (meet.flip (wipe a' b' y.1 (word w))) fun u' p => ?_
          rw [LinearMap.comp_apply, LinearMap.flip_apply, put_word, ih _ (by simp only [List.length_cons, p]; omega) w _ rfl, ← put_word, meet_put]
        have three : meet (wipe a' b' y.1 (word w)) (wipe c' d' z.1 (word u)) = meet (wipe c' d' z.1 (word u)) (wipe a' b' y.1 (word w)) := by
          refine keeps y.1 w a' b' (meet.flip (wipe c' d' z.1 (word u))) (meet (wipe c' d' z.1 (word u))) fun w' p => ?_
          refine keeps z.1 u c' d' (meet (word w')) (meet.flip (word w')) fun u' q => ?_
          exact ih _ (by omega) w' u' rfl
        rw [one, two, three]
      rw [← put_word, ← put_word, meet_put, meet_put, wipe_put, wipe_put, add_comm z.1 y.1]
      by_cases e : b = d
      · subst e
        simp only [if_true, Fintype.sum_bool, map_add, map_smul, key]
      · simp only [if_neg e, if_neg (Ne.symm e), map_add, map_smul, map_zero, key]

/-- The overlap is the same both ways, for all states. -/
theorem meet_comm (s t : Acts) : meet s t = meet t s := by
  induction s using every with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | mul a x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | one u =>
    induction t using every with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | mul a x hx => simp only [map_smul, LinearMap.smul_apply, hx]
    | one w => exact meet_word u w

/-- States that overlap with nothing. -/
def Void (x : Acts) : Prop := ∀ t, meet t x = 0

theorem Void.zero : Void 0 := fun _ => map_zero _

theorem Void.add {x y : Acts} (hx : Void x) (hy : Void y) : Void (x + y) := fun t => by rw [map_add, hx t, hy t, add_zero]

theorem Void.smul {x : Acts} (hx : Void x) (k : ℂ) : Void (k • x) := fun t => by rw [map_smul, hx t, smul_zero]

theorem Void.wipe {x : Acts} (hx : Void x) (a b : Bool) (y : Right) : Void (wipe a b y.1 x) := fun t => by rw [← meet_put, hx]

theorem Void.put {x : Acts} (hx : Void x) (l : Place × Bool) : Void (put l x) := fun t => by
  obtain ⟨⟨z, a⟩, b⟩ := l
  rw [meet_comm, meet_put, meet_comm, hx]

/-- A family of states overlaps with nothing if its members leave nothing at the end, and taking a letter away leads to combinations of members. -/
theorem void_of (A : Submodule ℂ Acts) (h : ∀ x ∈ A, close x = 0) (k : ∀ x ∈ A, ∀ (a b : Bool) (y : Right), Entries.wipe a b y.1 x ∈ A) {x : Acts} (hx : x ∈ A) : Void x := fun t => by
  induction t using every with
  | zero => simp
  | add s t hs ht => rw [map_add, LinearMap.add_apply, hs, ht, add_zero]
  | mul a s hs => rw [map_smul, LinearMap.smul_apply, hs, smul_zero]
  | one w =>
    induction w generalizing x with
    | nil => exact (meet_bare x).trans (h x hx)
    | cons l u ih =>
      obtain ⟨⟨y, a⟩, b⟩ := l
      rw [← put_word, meet_put]
      exact ih (k x hx a b y)

#print axioms wipe_bare
#print axioms wipe_put
#print axioms close_bare
#print axioms close_put
#print axioms meet_bare
#print axioms meet_put
#print axioms keeps
#print axioms meet_word
#print axioms meet_comm
#print axioms Void.zero
#print axioms Void.add
#print axioms Void.smul
#print axioms Void.wipe
#print axioms Void.put
#print axioms void_of
end Entries
