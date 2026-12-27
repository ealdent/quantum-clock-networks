import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max

/- A contact is the endpoint where a bare switch equality is imposed.
   No parent map, tree, ordering or height is supplied to the necessity theorem. -/
namespace InternalContact
open Finset
variable {V E D : Type} [DecidableEq E]

def Connected (a b : E → V) : Prop :=
  ∀ p : V → Prop, (∀ e, p (a e) ↔ p (b e)) → ∀ u v, p u → p v

structure Law (a b : E → V) (U : E → D → D) (ψ : V → Finset E → D) : Prop where
  edge : ∀ (e : E) (x : Finset E), ψ (b e) x =
    if e ∈ x then U e (ψ (a e) x) else ψ (a e) x
  touch : ∀ (e : E) (x : Finset E), e ∉ x → ψ (a e) (insert e x) = ψ (a e) x

variable {a b : E → V} {U : E → D → D} {ψ : V → Finset E → D}

theorem uniformOff (c : Connected a b) (L : Law a b U ψ) (u v : V) :
    ψ v ∅ = ψ u ∅ := by
  apply c (fun w => ψ w ∅ = ψ u ∅) _ u v rfl
  intro e
  simp [L.edge e]

theorem allZero [Zero D] (c : Connected a b) (L : Law a b U ψ)
    (pin : ∀ e, U e 0 = 0) (inj : ∀ e, Function.Injective (U e))
    (u : V) (hu : ψ u ∅ = 0) (x : Finset E) (v : V) : ψ v x = 0 := by
  induction x using Finset.induction_on generalizing v with
  | empty => exact (uniformOff c L u v).trans hu
  | @insert e x he ih =>
    apply c (fun w => ψ w (insert e x) = 0) _ (a e) v ((L.touch e x he).trans (ih _))
    intro f
    dsimp only
    rw [L.edge]
    split
    · exact ⟨fun h => (congrArg (U f) h).trans (pin f),
        fun h => inj f (h.trans (pin f).symm)⟩
    · exact Iff.rfl

theorem switched (L : Law a b U ψ) (e : E) (x : Finset E) (hx : e ∉ x) :
    ψ (b e) (insert e x) = U e (ψ (b e) x) := by
  rw [L.edge, if_pos (mem_insert_self _ _), L.touch e x hx, L.edge, if_neg hx]

theorem diamond (L : Law a b U ψ) (e f : E) (hne : e ≠ f) (meet : b e = b f) :
    U e (U f (ψ (b e) ∅)) = U f (U e (ψ (b e) ∅)) := by
  have A := switched L e {f} (by simpa using hne)
  have B := switched L f {e} (by simpa using hne.symm)
  have C := switched L e ∅ (notMem_empty _)
  have D' := switched L f ∅ (notMem_empty _)
  change ψ (b f) (insert f (insert e ∅)) = _ at B
  rw [← meet, insert_comm] at B
  rw [← meet] at D'
  change ψ (b e) {e} = _ at C
  change ψ (b e) {f} = _ at D'
  rw [← D', ← C, ← A]
  exact B

structure Cuts (a b : E → V) (t : E → V → ℕ) : Prop where
  left : ∀ e, t e (a e) = 0
  right : ∀ e, t e (b e) = 1
  other : ∀ e f, e ≠ f → t e (a f) = t e (b f)

theorem separate (c : Connected a b) (L : Law a b U ψ) (u : V)
    (moves : ∀ e, U e (ψ u ∅) ≠ ψ u ∅) :
    ∃ t, Cuts a b t := by
  classical
  refine ⟨fun e v => if ψ v {e} = ψ u ∅ then 0 else 1, ?_⟩
  constructor
  · intro e
    exact if_pos ((L.touch e ∅ (notMem_empty _)).trans (uniformOff c L u _))
  · intro e
    apply if_neg
    rw [show ψ (b e) {e} = _ from switched L e ∅ (notMem_empty _), uniformOff c L u]
    exact moves e
  · intro e f hef
    have h : ψ (b f) {e} = ψ (a f) {e} := by simp [L.edge, Ne.symm hef]
    simp only [h]

variable [Fintype E]

theorem height {t : E → V → ℕ} (K : Cuts a b t) (e : E) :
    (∑ f, t f (b e)) = (∑ f, t f (a e)) + 1 := by
  have h (f : E) : t f (b e) = t f (a e) + if e = f then 1 else 0 := by
    by_cases H : f = e
    · subst f
      simp [K.left, K.right]
    · simp [Ne.symm H, K.other f e H]
  simp_rw [h]
  rw [sum_add_distrib, sum_ite_eq, if_pos (mem_univ e)]

def Root (b : E → V) (r : V) := ∀ f, b f ≠ r

inductive Follows (a b : E → V) (r : V) : V → Prop
  | here : Follows a b r r
  | extend (e : E) : Follows a b r (a e) → Follows a b r (b e)

omit [DecidableEq E] [Fintype E] in
/-- If two contacts cannot point at one vertex, a source reaches everyone. -/
theorem spans (c : Connected a b) (inj : Function.Injective b)
    {r : V} (hr : Root b r) (v : V) : Follows a b r v := by
  apply c (Follows a b r) _ r v .here
  intro e
  refine ⟨Follows.extend e, ?_⟩
  intro path
  generalize he : b e = w at path
  cases path with
  | here => exact (hr e he).elim
  | extend f smaller => exact inj he ▸ smaller

omit [DecidableEq E] [Fintype E] in
theorem oneRoot (c : Connected a b) (inj : Function.Injective b)
    {r s : V} (hr : Root b r) (hs : Root b s) : r = s := by
  have q := spans c inj hr s
  cases q with
  | here => rfl
  | extend f _ => exact (hs f rfl).elim

/-- Every coherent solution with the indicated one- and two-switch tests
    forces a cut per link and a unique source, with no graph hypothesis
    except connectivity, finiteness and an inhabited vertex set. -/
theorem necessary [Fintype V] (c : Connected a b) (L : Law a b U ψ) (u : V)
    (moves : ∀ e, U e (ψ u ∅) ≠ ψ u ∅)
    (twist : ∀ e f, e ≠ f → U e (U f (ψ u ∅)) ≠ U f (U e (ψ u ∅))) :
    (∃ t, Cuts a b t) ∧ Function.Injective b ∧
    (∃! r, Root b r) ∧ (∀ r, Root b r → ∀ v, Follows a b r v) := by
  classical
  have inj : Function.Injective b := by
    intro e f meet
    by_contra ne
    have h := diamond L e f ne meet
    rw [uniformOff c L u] at h
    exact twist e f ne h
  obtain ⟨t,K⟩ := separate c L u moves
  obtain ⟨r,_,low⟩ := exists_min_image univ (fun v => ∑ e, t e v) ⟨u,mem_univ u⟩
  have hr : Root b r := by
    intro e he
    have h := low (a e) (mem_univ _)
    rw [← he, height K e] at h
    omega
  exact ⟨⟨t,K⟩,inj,⟨r,hr,fun _ hs => oneRoot c inj hs hr⟩,fun _ h => spans c inj h⟩

/- The all-off vector determines every tensor entry. First compare two
    switch values on the protected component, without any time order. -/
omit [Fintype E] in
theorem unchanged (c : Connected a b) (L : Law a b U ψ)
    (inj : ∀ e, Function.Injective (U e)) {t : E → V → ℕ} (K : Cuts a b t)
    (e : E) (x : Finset E) (hx : e ∉ x) (v : V) (hv : t e v = 0) :
    ψ v (insert e x) = ψ v x := by
  let p := fun w => t e w = 0 → ψ w (insert e x) = ψ w x
  suffices H : ∀ f, p (a f) ↔ p (b f) from
    c p H (a e) v (fun _ => L.touch e x hx) hv
  intro f
  unfold p
  by_cases h : e = f
  · subst f
    exact ⟨fun _ hh => by rw [K.right] at hh; contradiction, fun _ _ => L.touch e x hx⟩
  · rw [K.other _ _ h, L.edge, L.edge f x]
    by_cases g : f ∈ x
    · simp [g, (inj f).eq_iff]
    · simp [g, Ne.symm h]

omit [DecidableEq E] [Fintype E] in
theorem sourceSide (c : Connected a b) (single : Function.Injective b)
    {r : V} (hr : Root b r) {t : E → V → ℕ} (K : Cuts a b t) (e : E) :
    t e r = 0 := by
  have aux (v : V) (path : Follows a b r v) (h : t e v = 0) : t e r = 0 := by
    induction path with
    | here => exact h
    | extend f _ ih =>
      by_cases ne : e = f
      · subst f
        rw [K.right] at h
        contradiction
      · exact ih ((K.other e f ne).trans h)
  exact aux (a e) (spans c single hr _) (K.left e)

omit [Fintype E] in
theorem determined (c : Connected a b) (single : Function.Injective b)
    {t : E → V → ℕ} (K : Cuts a b t) (inj : ∀ e, Function.Injective (U e))
    {r : V} (hr : Root b r) {χ : V → Finset E → D}
    (L : Law a b U ψ) (M : Law a b U χ) (agree : ψ r ∅ = χ r ∅) (v : V)
    (x : Finset E) : ψ v x = χ v x := by
  have base : ψ r x = χ r x := by
    induction x using Finset.induction_on with
    | empty => exact agree
    | @insert e y hy ih =>
      have s := sourceSide c single hr K e
      rw [unchanged c L inj K e y hy r s, unchanged c M inj K e y hy r s]
      exact ih
  have path := spans c single hr v
  induction path with
  | here => exact base
  | extend f _ ih => rw [L.edge, M.edge, ih]

/-- Construct a solution for every vector from the cut certificate.
    The recursion is indexed by a height derived from the cuts. -/
theorem sufficient {t : E → V → ℕ} (K : Cuts a b t) (single : Function.Injective b)
    (U : E → D → D) (z : D) :
    ∃ φ, Law a b U φ ∧ ∀ r, Root b r → ∀ x, φ r x = z := by
  classical
  let H (v : V) := ∑ e, t e v
  let fill : ℕ → V → Finset E → D := Nat.rec (motive := fun _ => V → Finset E → D)
    (fun _ _ => z)
    (fun _ prev v x => if h : ∃ e, b e = v then
      if h.choose ∈ x then U h.choose (prev (a h.choose) x) else prev (a h.choose) x
      else z)
  have step (n : ℕ) (e : E) (x : Finset E) :
      fill (n+1) (b e) x = if e ∈ x then U e (fill n (a e) x) else fill n (a e) x := by
    have g : ∃ f, b f = b e := ⟨e,rfl⟩
    dsimp only [fill, Nat.rec]
    rw [dif_pos g, single g.choose_spec]
  have base (n : ℕ) (r : V) (hr : Root b r) (x : Finset E) : fill n r x = z := by
    cases n with
    | zero => rfl
    | succ n =>
      have g : ¬ ∃ e, b e = r := by rintro ⟨e,h⟩; exact hr e h
      dsimp only [fill, Nat.rec]
      rw [dif_neg g]
  refine ⟨fun v => fill (H v) v, ⟨?_,?_⟩,fun r hr x => base _ r hr x⟩
  · intro e x
    rw [show H (b e) = H (a e) + 1 from height K e, step]
  · intro e x hx
    have fresh (n : ℕ) (v : V) (hv : t e v = 0) :
        fill n v (insert e x) = fill n v x := by
      induction n generalizing v with
      | zero => rfl
      | succ n ih =>
        by_cases hv' : ∃ f, b f = v
        · obtain ⟨f,rfl⟩ := hv'
          have h : e ≠ f := by
            rintro rfl
            rw [K.right] at hv
            contradiction
          rw [step, step, ih (a f) ((K.other e f h).trans hv)]
          simp [Ne.symm h]
        · have hr : Root b v := by intro f hf; exact hv' ⟨f,hf⟩
          exact (base (n+1) v hr _).trans (base (n+1) v hr _).symm
    exact fresh _ _ (K.left e)

#print axioms allZero
#print axioms switched
#print axioms diamond
#print axioms separate
#print axioms height
#print axioms spans
#print axioms necessary
#print axioms unchanged
#print axioms determined
#print axioms sufficient
end InternalContact
