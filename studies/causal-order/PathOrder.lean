import Init

/-!
List-level certificates for an order on edge events.

The graph-to-trace reduction is an external hypothesis. There is no definition
of a graph, signaling, or a quantum circuit here. In a rooted block tree of
bridges and triangles, an entry edge contributes the first rank for the block.
The opposite edge of a triangle, if traversed, contributes the next rank.
In a longer cycle two traversals have incompatible middle edges.
-/

namespace PathOrder
universe u
variable {E : Type u}

/-- A schedule is a single asymmetric, transitive relation respected by
every listed trace. Equal ranks can leave mutually exclusive events unordered. -/
def Scheduled (traces : List E → Prop) : Prop :=
  ∃ R : E → E → Prop, (∀ a b, R a b → R b a → False) ∧
    (∀ a b c, R a b → R b c → R a c) ∧
    ∀ p, traces p → p.Pairwise R

theorem middle {R : E → E → Prop} (pre post : List E) (a b : E)
    (h : (pre ++ a :: b :: post).Pairwise R) : R a b := by
  induction pre with
  | nil =>
    change (a :: b :: post).Pairwise R at h
    cases h with
    | cons rel _ => exact rel b (.head _)
  | cons e pre ih =>
    change (e :: (pre ++ a :: b :: post)).Pairwise R at h
    cases h with
    | cons _ h' => exact ih h'

/-- Even different prefixes and suffixes cannot resolve opposite witness pairs. -/
theorem conflict {traces : List E → Prop} (a b : E) (p q s t : List E)
    (h : traces (p ++ a :: b :: s)) (j : traces (q ++ b :: a :: t)) :
    ¬ Scheduled traces := by
  intro good
  obtain ⟨R, asymm, _, ok⟩ := good
  exact asymm a b (middle p s a b (ok _ h)) (middle q t b a (ok _ j))

/-- A cycle whose successive edge labels are start, a, b, tail..., finish.
Both rooted paths stop before returning to the entry vertex. -/
theorem cycle_conflict {traces : List E → Prop} (pre tail : List E)
    (start a b finish : E)
    (cw : traces ((pre ++ [start]) ++ a :: b :: tail))
    (ccw : traces (((pre ++ [finish]) ++ tail.reverse) ++ [b, a])) :
    ¬ Scheduled traces :=
  conflict a b (pre ++ [start]) ((pre ++ [finish]) ++ tail.reverse) tail [] cw ccw

/-- Concatenation of blocks in increasing levels. A singleton block step
uses an entry edge of a bridge or triangle. A two-edge block step traverses
a triangle from the entry to the opposite edge. The full rank map is shared
across all paths, whereas the block sizes can vary. -/
inductive Blocks (rank : E → Nat) : Nat → List E → Prop where
  | stop (d : Nat) : Blocks rank d []
  | single {a d p} : rank a = d → Blocks rank (d+2) p → Blocks rank d (a :: p)
  | double {a b d p} : rank a = d → rank b = d+1 →
      Blocks rank (d+2) p → Blocks rank d (a :: b :: p)

variable {rank : E → Nat} {d : Nat} {p : List E}

theorem lower (h : Blocks rank d p) : ∀ e ∈ p, d ≤ rank e := by
  induction h with
  | stop => intro e he; cases he
  | @single a d p ha _ ih =>
    intro e he
    cases he with
    | head => exact Nat.le_of_eq ha.symm
    | tail _ he => exact Nat.le_trans (Nat.le_add_right _ _) (ih e he)
  | @double a b d p ha hb _ ih =>
    intro e he
    cases he with
    | head => exact Nat.le_of_eq ha.symm
    | tail _ he =>
      cases he with
      | head => exact Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq hb.symm)
      | tail _ he => exact Nat.le_trans (Nat.le_add_right _ _) (ih e he)

theorem increasing (h : Blocks rank d p) :
    p.Pairwise (fun a b => rank a < rank b) := by
  induction h with
  | stop => exact .nil
  | @single a d p ha rest ih =>
    refine .cons ?_ ih
    intro e he
    exact ha.symm ▸ (Nat.le_trans (Nat.le_succ (d+1)) (lower rest e he) :
      d+1 ≤ rank e)
  | @double a b d p ha hb rest ih =>
    refine .cons ?_ (.cons ?_ ih)
    · intro e he
      cases he with
      | head => exact ha.symm ▸ (Nat.le_of_eq hb.symm : d+1 ≤ rank b)
      | tail _ he =>
        exact ha.symm ▸ (Nat.le_trans (Nat.le_succ (d+1)) (lower rest e he) :
          d+1 ≤ rank e)
    · intro e he
      exact hb.symm ▸ (lower rest e he : d+2 ≤ rank e)

theorem block_schedule {traces : List E → Prop} (rank : E → Nat)
    (cert : ∀ p, traces p → Blocks rank 0 p) : Scheduled traces :=
  ⟨fun a b => rank a < rank b,
   fun a _ h k => Nat.lt_irrefl (rank a) (Nat.lt_trans h k),
   fun _ _ _ h k => Nat.lt_trans h k,
   fun p hp => increasing (cert p hp)⟩

#print axioms middle
#print axioms conflict
#print axioms cycle_conflict
#print axioms lower
#print axioms increasing
#print axioms block_schedule
end PathOrder
