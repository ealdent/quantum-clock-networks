import Init

/-!
Independent flips. These proofs apply to maps on an arbitrary state type.
No order on the sites is assumed. Commuting involutions give an action on
the orbit of a seed, possibly with repeated states. An additional covariant
bit readout separates those states and gives explicit product coordinates.
-/
namespace Flip

variable {I X : Type}

structure Family (I X : Type) where
  T : I → X → X
  commute : ∀ i j z, T i (T j z) = T j (T i z)
  twice : ∀ i z, T i (T i z) = z

def plus (x y : I → Bool) : I → Bool := fun i => x i ^^ y i

def zero : I → Bool := fun _ => false

variable (F : Family I X)

def act (x : I → Bool) : List I → X → X
  | [], z => z
  | i :: is, z => if x i then F.T i (act x is z) else act x is z

theorem act_zero (w : List I) (z : X) : act F zero w z = z := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [act, zero, ih]

theorem commute_act (x : I → Bool) (w : List I) (i : I) (z : X) :
    act F x w (F.T i z) = F.T i (act F x w z) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [act, act, ih]
    cases x j
    · rfl
    · exact F.commute j i _

theorem combine (x y : I → Bool) (w : List I) (z : X) :
    act F x w (act F y w z) = act F (plus x y) w z := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [act]
    change _ = if x i ^^ y i then _ else _
    cases hx : x i <;> cases hy : y i <;>
      simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, if_true,
        Bool.false_eq_true, if_false, commute_act, ih, F.twice]

theorem undo (x : I → Bool) (w : List I) (z : X) :
    act F x w (act F x w z) = z := by
  have h : plus x x = zero := by funext i; exact Bool.xor_self _
  rw [combine, h, act_zero]

variable [DecidableEq I]

def toggle (i : I) (x : I → Bool) : I → Bool :=
  fun j => if j = i then !x j else x j

omit [DecidableEq I] in
theorem act_congr (x y : I → Bool) (w : List I) (z : X) (h : ∀ i ∈ w, x i = y i) :
    act F x w z = act F y w z := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [act, act, h i (List.mem_cons_self ..),
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

/-- In the orbit generated from z each physical flip acts as a bit toggle.
    Distinct tags need not yet denote distinct states. -/
theorem flip_act (w : List I) (nd : w.Nodup) {i : I} (hi : i ∈ w)
    (x : I → Bool) (z : X) :
    F.T i (act F x w z) = act F (toggle i x) w z := by
  induction w with
  | nil => simp at hi
  | cons j w ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [act, act]
    by_cases h : j = i
    · subst j
      have eq := act_congr F (toggle i x) x w z
        (fun k hk => by simp [toggle, show k ≠ i from fun e => fresh (e ▸ hk)])
      rw [eq]
      have he : toggle i x i = !x i := by simp [toggle]
      rw [he]
      cases x i
      · rfl
      · exact F.twice i _
    · have he : toggle i x j = x j := by simp [toggle, h]
      rw [he, ← ih tail ((List.mem_cons.mp hi).resolve_left (Ne.symm h))]
      cases x j
      · rfl
      · exact F.commute i j _

/-- Words may revisit sites. Execution here reads a list left to right. -/
def run : List I → X → X
  | [], z => z
  | i :: is, z => run is (F.T i z)

def update : List I → (I → Bool) → I → Bool
  | [], x => x
  | i :: is, x => update is (toggle i x)

theorem path (w : List I) (nd : w.Nodup) (s : List I) (sub : s ⊆ w)
    (x : I → Bool) (z : X) :
    run F s (act F x w z) = act F (update s x) w z := by
  induction s generalizing x with
  | nil => rfl
  | cons i s ih =>
    rw [run, update, flip_act F w nd (sub (List.mem_cons_self ..))]
    exact ih (fun {_} h => sub (List.mem_cons_of_mem _ h)) _

theorem from_seed (w : List I) (nd : w.Nodup) (s : List I) (sub : s ⊆ w) (z : X) :
    run F s z = act F (update s zero) w z := by
  simpa only [act_zero] using path F w nd s sub zero z

theorem parity (s : List I) (nd : s.Nodup) (x : I → Bool) (i : I) :
    update s x i = (decide (i ∈ s) ^^ x i) := by
  induction s generalizing x with
  | nil => simp [update]
  | cons j s ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [update, ih tail]
    by_cases h : i = j
    · subst i
      simp [fresh, toggle]
    · simp [List.mem_cons, h, toggle]

theorem same_set (s t : List I) (ns : s.Nodup) (nt : t.Nodup)
    (eq : ∀ i, i ∈ s ↔ i ∈ t) (z : X) : run F s z = run F t z := by
  have sub : t ⊆ s := fun {i} hi => (eq i).mpr hi
  have same : update s zero = update t zero := by
    funext i
    rw [parity s ns, parity t nt]
    simp [eq i]
  rw [from_seed F s ns s (fun {_} h => h), from_seed F s ns t sub, same]

/-- A covariant readout is an extra hypothesis only for the results below. -/
def Records (read : X → I → Bool) : Prop :=
  ∀ i z, read (F.T i z) = toggle i (read z)

variable (read : X → I → Bool)

theorem read_act (records : Records F read) (w : List I) (nd : w.Nodup)
    (x : I → Bool) (z : X) (i : I) :
    read (act F x w z) i = ((decide (i ∈ w) && x i) ^^ read z i) := by
  induction w with
  | nil => simp [act]
  | cons j w ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [act]
    cases h : x j
    · simp only [Bool.false_eq_true, if_false, ih tail]
      by_cases e : i = j
      · subst i
        simp [h]
      · simp [e]
    · simp only [if_true, records j _, toggle, ih tail]
      by_cases e : i = j
      · subst i
        simp [h, fresh]
      · simp [e]

theorem read_all (records : Records F read) (w : List I) (nd : w.Nodup)
    (full : ∀ i, i ∈ w) (x : I → Bool) (z : X) :
    read (act F x w z) = plus x (read z) := by
  funext i
  simp [read_act F read records w nd, full i, plus]

theorem separated (records : Records F read) (w : List I) (nd : w.Nodup)
    (full : ∀ i, i ∈ w) (z : X) :
    Function.Injective (fun x => act F x w z) := by
  intro x y h
  have he := congrArg read h
  change read (act F x w z) = read (act F y w z) at he
  rw [read_all F read records w nd full, read_all F read records w nd full] at he
  funext i
  have hx : (x i ^^ read z i) = (y i ^^ read z i) := congrFun he i
  cases e : read z i <;> simp [e] at hx <;> exact hx

/-- The residual coordinate is a state in the zero-record sector. -/
def residual (w : List I) (z : X) : X := act F (read z) w z

theorem residual_blank (records : Records F read) (w : List I) (nd : w.Nodup)
    (full : ∀ i, i ∈ w) (z : X) : read (residual F read w z) = zero := by
  unfold residual
  rw [read_all F read records w nd full]
  funext i
  exact Bool.xor_self _

omit [DecidableEq I] in
theorem restore (w : List I) (z : X) : act F (read z) w (residual F read w z) = z :=
  undo F (read z) w z

theorem coordinates (records : Records F read) (w : List I) (nd : w.Nodup)
    (full : ∀ i, i ∈ w) (x : I → Bool) (z : X) (blank : read z = zero) :
    read (act F x w z) = x ∧ residual F read w (act F x w z) = z := by
  have h : read (act F x w z) = x := by
    rw [read_all F read records w nd full, blank]
    funext i
    exact Bool.xor_false _
  refine ⟨h, ?_⟩
  unfold residual
  rw [h, undo]

theorem residual_invariant (records : Records F read) (w : List I) (nd : w.Nodup)
    (full : ∀ i, i ∈ w) (i : I) (z : X) :
    residual F read w (F.T i z) = residual F read w z := by
  have h := (coordinates F read records w nd full (toggle i (read z))
    (residual F read w z) (residual_blank F read records w nd full z)).2
  rw [← flip_act F w nd (full i), restore] at h
  exact h

end Flip
