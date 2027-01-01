import Nearby

/- Moving all points of a state by the same amount. Overlaps depend on sums of points only. So a shift can be moved from one side of an overlap to the other. An imaginary shift is a shift in time and keeps all overlaps. -/
namespace Shift
open Swaps Mirror Weave Entries Relations Conjugate
open scoped ComplexConjugate

/-- The amounts by which a point can be moved without leaving the region: those that do not go to the left. -/
abbrev Ahead := {k : ℂ // 0 ≤ k.re}

/-- A point moved by `k`. -/
def shifted (k : Ahead) (z : Right) : Right := ⟨z.1 + k.1, by rw [Complex.add_re]; linarith [z.2, k.2]⟩

/-- A word with all points moved by `k`. -/
def carried (k : Ahead) (w : Word Place) : Word Place := w.map fun l => ((shifted k l.1.1, l.1.2), l.2)

/-- A combination of words with all points moved by `k`. -/
noncomputable def shift (k : Ahead) : Acts →ₗ[ℂ] Acts := spread fun w => word (carried k w)

theorem shift_word (k : Ahead) (w : Word Place) : shift k (word w) = word (carried k w) := spread_word _ w

theorem shift_bare (k : Ahead) : shift k bare = bare := shift_word k []

theorem shift_put (k : Ahead) (z : Right) (a b : Bool) (s : Acts) : shift k (put ((z, a), b) s) = put ((shifted k z, a), b) (shift k s) := by
  refine LinearMap.congr_fun (f := shift k ∘ₗ put ((z, a), b)) (g := put ((shifted k z, a), b) ∘ₗ shift k) (agree fun w => ?_) s
  simp only [LinearMap.comp_apply, put_word, shift_word]
  rfl

/-- Taking a letter away after a shift is the same as taking a shifted letter away before it. -/
theorem wipe_shift (k : Ahead) (a b : Bool) (y : ℂ) (s : Acts) : wipe a b y (shift k s) = shift k (wipe a b (y + k.1) s) := by
  refine LinearMap.congr_fun (f := wipe a b y ∘ₗ shift k) (g := shift k ∘ₗ wipe a b (y + k.1)) (agree fun w => ?_) s
  simp only [LinearMap.comp_apply]
  induction w generalizing a b with
  | nil =>
    change wipe a b y (shift k bare) = shift k (wipe a b (y + k.1) bare)
    rw [shift_bare, wipe_bare, wipe_bare]
    split_ifs
    · exact (shift_bare k).symm
    · exact (map_zero _).symm
  | cons l r ih =>
    obtain ⟨⟨z, c⟩, d⟩ := l
    have e : y + (shifted k z).1 = y + k.1 + z.1 := by simp only [shifted]; ring
    rw [← put_word, shift_put, wipe_put, wipe_put, e]
    simp only [map_smul, map_add, shift_put, ih, Fintype.sum_bool]
    split_ifs
    · simp only [map_smul, map_add, shift_put]
    · rw [map_zero]

theorem close_shift (k : Ahead) (s : Acts) : close (shift k s) = close s := by
  refine LinearMap.congr_fun (f := close ∘ₗ shift k) (g := close) (agree fun w => ?_) s
  rw [LinearMap.comp_apply]
  induction w with
  | nil => exact congrArg close (shift_bare k)
  | cons l r ih =>
    obtain ⟨⟨z, c⟩, d⟩ := l
    rw [← put_word, shift_put, close_put, close_put, ih]

/-- **A shift can be moved to the other side of an overlap.** -/
theorem meet_shift (k : Ahead) (s t : Acts) : meet (shift k s) t = meet s (shift k t) := by
  have : meet ∘ₗ shift k = meet.compl₂ (shift k) := agree fun w => LinearMap.ext fun t => by
    rw [LinearMap.compl₂_apply, LinearMap.comp_apply]
    induction w generalizing t with
    | nil =>
      change meet (shift k bare) t = meet bare (shift k t)
      rw [shift_bare, meet_bare, meet_bare, close_shift]
    | cons l u ih =>
      obtain ⟨⟨y, a⟩, b⟩ := l
      rw [← put_word, shift_put, meet_put, meet_put, ih, wipe_shift]
      rfl
  exact LinearMap.congr_fun (LinearMap.congr_fun this s) t

theorem shift_add (k m : Ahead) (s : Acts) : shift k (shift m s) = shift ⟨m.1 + k.1, by rw [Complex.add_re]; linarith [k.2, m.2]⟩ s := by
  refine LinearMap.congr_fun (f := shift k ∘ₗ shift m) (agree fun w => ?_) s
  rw [LinearMap.comp_apply, shift_word, shift_word, shift_word]
  refine congrArg word ?_
  simp only [carried, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  exact Prod.ext (Prod.ext (Subtype.ext (add_assoc _ _ _)) rfl) rfl

theorem shift_zero (s : Acts) : shift ⟨0, le_rfl⟩ s = s := by
  refine LinearMap.congr_fun (f := shift _) (g := LinearMap.id) (agree fun w => ?_) s
  rw [shift_word, LinearMap.id_apply]
  refine congrArg word ?_
  conv_rhs => rw [← List.map_id w]
  exact List.map_congr_left fun l _ => Prod.ext (Prod.ext (Subtype.ext (add_zero _)) rfl) rfl

/-- The reflected amount. -/
def Ahead.bar (k : Ahead) : Ahead := ⟨conj k.1, by rw [Complex.conj_re]; exact k.2⟩

theorem bar_shift (k : Ahead) (s : Acts) : bar facing (shift k s) = shift k.bar (bar facing s) := by
  induction s using every with
  | zero => simp
  | add x y hx hy => simp only [map_add, bar_add, hx, hy]
  | mul a x hx => simp only [map_smul, bar_smul, hx]
  | one w =>
    rw [shift_word, bar_word, bar_word, shift_word]
    refine congrArg word ?_
    simp only [carried, mirror, List.map_map]
    exact List.map_congr_left fun l _ => Prod.ext (Prod.ext (Subtype.ext (map_add _ _ _)) rfl) rfl

theorem shift_void (k : Ahead) {x : Acts} (h : Void x) : Void (shift k x) := fun t => by rw [← meet_shift]; exact h _

/-- A state with all points moved by `k`. -/
noncomputable def move (k : Ahead) : State →ₗ[ℂ] State := voids.mapQ voids (shift k) fun _ h => shift_void k h

theorem move_state (k : Ahead) (s : Acts) : move k (state s) = state (shift k s) := rfl

theorem move_vac (k : Ahead) : move k vac = vac := congrArg state (shift_bare k)

/-- **Moving in time moves the operators.** -/
theorem move_entry (k : Ahead) (a b : Bool) (z : Right) (q : State) : move k (entry a b z q) = entry a b (shifted k z) (move k q) := by
  obtain ⟨s, rfl⟩ := state_surjective q
  exact congrArg state (shift_put k z a b s)

theorem product_move (k : Ahead) (q r : State) : product (move k q) r = product q (move k r) := by
  obtain ⟨s, rfl⟩ := state_surjective q
  obtain ⟨t, rfl⟩ := state_surjective r
  exact meet_shift k s t

theorem back_move (k : Ahead) (q : State) : back (move k q) = move k.bar (back q) := by
  obtain ⟨s, rfl⟩ := state_surjective q
  exact congrArg state (bar_shift k s)

theorem move_add (k m : Ahead) (q : State) : move k (move m q) = move ⟨m.1 + k.1, by rw [Complex.add_re]; linarith [k.2, m.2]⟩ q := by
  obtain ⟨s, rfl⟩ := state_surjective q
  exact congrArg state (shift_add k m s)

theorem move_zero (q : State) : move ⟨0, le_rfl⟩ q = q := by
  obtain ⟨s, rfl⟩ := state_surjective q
  exact congrArg state (shift_zero s)

#print axioms shift_word
#print axioms shift_bare
#print axioms shift_put
#print axioms wipe_shift
#print axioms close_shift
#print axioms meet_shift
#print axioms shift_add
#print axioms shift_zero
#print axioms bar_shift
#print axioms shift_void
#print axioms move_state
#print axioms move_vac
#print axioms move_entry
#print axioms product_move
#print axioms back_move
#print axioms move_add
#print axioms move_zero
end Shift
