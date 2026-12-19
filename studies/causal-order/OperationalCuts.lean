import Init

/-!
Order from joint marginal tests, without fixing a schedule.

An experiment maps each independently chosen setting at each site, and each
Boolean event on the outputs, to a value (typically the event probability).
Autonomy means that all joint tests supported on D ignore settings off D.
The lemmas below concern such tables and abstract intersection-closed
families. They do not assume the tables came from a quantum process, or
verify the positive-operator realization of Horn rules in the text.

Path runs *backwards* through a candidate total order. Each step drops one
site from an autonomous retained set. A complete path certifies compatibility,
not the unique mechanism, and no test conditions on a selected outcome.
-/
namespace OperationalCuts

abbrev Cut (E : Type) := E → Prop
abbrev Family (E : Type) := Cut E → Prop
variable {E X Y R : Type}
def top : Cut E := fun _ => True
def bot : Cut E := fun _ => False
def meet (D F : Cut E) : Cut E := fun i => D i ∧ F i
def inside (D F : Cut E) : Prop := ∀ i, D i → F i
def closed (A : Family E) : Prop := ∀ D F, A D → A F → A (meet D F)
def sameOn (D : Cut E) (x y : E → X) : Prop := ∀ i, D i → x i = y i

def supported (D : Cut E) (f : (E → Y) → Bool) : Prop :=
  ∀ u v, sameOn D u v → f u = f v

def autonomous (val : (E → X) → ((E → Y) → Bool) → R) (D : Cut E) : Prop :=
  ∀ f, supported D f → ∀ x y, sameOn D x y → val x f = val y f

theorem autonomous_closed (val : (E → X) → ((E → Y) → Bool) → R) :
    closed (autonomous val) := by
  classical
  intro D F hD hF f supp x y agree
  let z : E → X := fun i => if D i then x i else y i
  have subD : supported D f := fun u v h => supp u v (fun i hi => h i hi.1)
  have subF : supported F f := fun u v h => supp u v (fun i hi => h i hi.2)
  have xz : sameOn D x z := by
    intro i hi
    simp [z, hi]
  have zy : sameOn F z y := by
    intro i hi
    by_cases hd : D i
    · simpa [z, hd] using agree i ⟨hd, hi⟩
    · simp [z, hd]
  exact (hD f subD x z xz).trans (hF f subF z y zy)

def deletes (D F : Cut E) (i : E) : Prop :=
  D i ∧ ∀ a, F a ↔ D a ∧ a ≠ i

inductive Path (A : Family E) : Cut E → Cut E → Prop
  | stay {D} (good : A D) : Path A D D
  | step {D F G i} (good : A D) (move : deletes D F i) (tail : Path A F G) :
      Path A D G

variable {A : Family E} {D F G : Cut E}
theorem Path.start (p : Path A D F) : A D := by
  cases p with
  | stay good => exact good
  | step good _ _ => exact good

theorem Path.finish (p : Path A D F) : A F := by
  induction p with
  | stay good => exact good
  | step _ _ _ ih => exact ih

theorem Path.subset (p : Path A D F) : inside F D := by
  induction p with
  | stay => exact fun _ h => h
  | step _ move _ ih => exact fun a h => ((move.2 a).mp (ih a h)).1

theorem Path.append (p : Path A D F) (q : Path A F G) : Path A D G := by
  induction p with
  | stay => exact q
  | step good move _ ih => exact .step good move (ih q)

theorem Path.restrict (p : Path A D F) (h : closed A) (g : A G) :
    Path A (meet G D) (meet G F) := by
  induction p with
  | stay good => exact .stay (h _ _ g good)
  | @step D F H i good move _ ih =>
    by_cases hg : G i
    · refine .step (h _ _ g good) (i := i) ⟨⟨hg, move.1⟩, ?_⟩ ih
      intro a
      exact ⟨fun ⟨x,y⟩ => ⟨⟨x, ((move.2 a).mp y).1⟩, ((move.2 a).mp y).2⟩,
        fun ⟨⟨x,y⟩,z⟩ => ⟨x, (move.2 a).mpr ⟨y,z⟩⟩⟩
    · have eq : meet G D = meet G F := by
        funext a
        apply propext
        exact ⟨fun ⟨x,y⟩ => ⟨x, (move.2 a).mpr ⟨y, fun e => hg (e ▸ x)⟩⟩,
          fun ⟨x,y⟩ => ⟨x, ((move.2 a).mp y).1⟩⟩
      rw [eq]
      exact ih

def reachable (A : Family E) (D : Cut E) := Path A top D

theorem onward (h : closed A) (g : A G) (p : reachable A F) :
    Path A G (meet G F) := by
  have q := Path.restrict p h g
  have eq : meet G top = G := by
    funext a
    exact propext ⟨fun x => x.1, fun x => ⟨x, trivial⟩⟩
  rw [eq] at q
  exact q

theorem reachable_closed (h : closed A) : closed (reachable A) :=
  fun _ _ p q => Path.append p (onward h (Path.finish p) q)

-- Every legal choice of the next last site preserves the existence of a
-- completion. This holds even below autonomous sets that are unreachable.
theorem greedy (h : closed A) (full : reachable A bot) (good : A G) :
    Path A G bot := by
  have q := onward h good full
  have eq : meet G bot = bot := by
    funext a
    exact propext ⟨fun x => x.2, fun x => False.elim x⟩
  rw [eq] at q
  exact q

-- A cut is a prefix of at least one complete ordering exactly when it is
-- reachable, provided some complete ordering exists.
def prefixOfOrder (A : Family E) (D : Cut E) :=
  reachable A D ∧ Path A D bot

theorem prefix_iff (h : closed A) (full : reachable A bot) :
    prefixOfOrder A D ↔ reachable A D :=
  ⟨fun x => x.1, fun p => ⟨p, greedy h full (Path.finish p)⟩⟩

def forced (A : Family E) (i j : E) :=
  ∀ D, prefixOfOrder A D → D j → D i

def stalledKeeping (A : Family E) (D : Cut E) (j : E) :=
  ∀ F i, deletes D F i → A F → F j → False

theorem stalled_unique_end {j : E} (p : Path A D F) (stall : stalledKeeping A D j)
    (keep : F j) : D = F := by
  cases p with
  | stay => rfl
  | step _ move tail =>
    exact False.elim (stall _ _ move tail.start (tail.subset _ keep))

-- Stop the backward deletion algorithm just before it would have to delete
-- j. The surviving sites are precisely j and its mandatory predecessors.
theorem forced_by_peeling {i j : E} (h : closed A) (full : reachable A bot)
    (p : reachable A D) (keep : D j) (stall : stalledKeeping A D j) :
    forced A i j ↔ D i := by
  constructor
  · exact fun f => f D ((prefix_iff h full).mpr p) keep
  · intro hi F pref fj
    have eq := stalled_unique_end (onward h (Path.finish p) pref.1) stall ⟨keep, fj⟩
    have both : meet D F i := (congrArg (fun K : Cut E => K i) eq).mp hi
    exact both.2

-- Nontrivial implications have a nonempty premise and a head outside it.
def horn (A : Family E) (P : Cut E) (i : E) :=
  (∃ a, P a) ∧ ¬P i ∧ ∀ D, A D → inside P D → D i

def models (rules : Cut E → E → Prop) (D : Cut E) :=
  ∀ P i, rules P i → inside P D → D i

theorem models_closed (rules : Cut E → E → Prop) : closed (models rules) :=
  fun _ _ h k P i r sub =>
    ⟨h P i r (fun a x => (sub a x).1), k P i r (fun a x => (sub a x).2)⟩

-- Finite intersection-closed families containing top and bot satisfy this
-- arbitrary-intersection hypothesis; stated directly to avoid cardinality APIs.
def allMeets (A : Family E) :=
  ∀ Q : Family E, (∀ D, Q D → A D) → A (fun i => ∀ D, Q D → D i)

theorem horn_exact (h : allMeets A) (empty : A bot) (D : Cut E) :
    A D ↔ models (horn A) D := by
  constructor
  · exact fun good _ _ r sub => r.2.2 _ good sub
  intro valid
  let supers : Family E := fun F => A F ∧ inside D F
  let hull : Cut E := fun i => ∀ F, supers F → F i
  have good : A hull := h supers (fun _ t => t.1)
  have eq : hull = D := by
    funext i
    apply propext
    constructor
    · intro mem
      by_cases here : D i
      · exact here
      have nonempty : ∃ a, D a := by
        apply Classical.byContradiction
        intro none
        exact mem bot ⟨empty, fun a t => False.elim (none ⟨a,t⟩)⟩
      exact valid D i ⟨nonempty, here, fun F ok sub => mem F ⟨ok,sub⟩⟩ (fun _ t => t)
    · exact fun di _ t => t.2 i di
  rw [eq] at good
  exact good

#print axioms autonomous_closed
#print axioms reachable_closed
#print axioms greedy
#print axioms prefix_iff
#print axioms forced_by_peeling
#print axioms models_closed
#print axioms horn_exact
end OperationalCuts
