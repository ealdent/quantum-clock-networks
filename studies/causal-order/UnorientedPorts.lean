import Init

/-!
The exact combinatorial problem for an unoriented, two-port process tensor.

Use a strict ranking of sites (later means larger). Each monomial touches
some ports. In the operator application a prescribed order is compatible
precisely when every monomial touches only the input port at its latest
site. This last-site test is the hypothesis of the combinatorial analysis,
not a Lean result about quantum operators.

Theorems do not require finiteness or rank injectivity. The intended
application is to a finite site set with pairwise distinct ranks.
-/
namespace UnorientedPorts

variable {Site Term : Type}

abbrev Support (Site Term : Type) := Term → Site → Bool → Prop

def latest (hit : Support Site Term) (rank : Site → Nat) (t : Term) (i : Site) :=
  ∀ j b, hit t j b → rank j ≤ rank i

def compatible (hit : Support Site Term) (rank : Site → Nat) :=
  ∃ input : Site → Bool, ∀ t i b, hit t i b → latest hit rank t i → b = input i

-- If two terms touch opposite ports at i, at least one of the two terms
-- must touch another, later site. The two terms need not be distinct.
def rules (hit : Support Site Term) (rank : Site → Nat) :=
  ∀ i u v, hit u i false → hit v i true →
    ∃ j b, (hit u j b ∨ hit v j b) ∧ rank i < rank j

theorem ports_eliminated (hit : Support Site Term) (rank : Site → Nat) :
    compatible hit rank ↔ rules hit rank := by
  constructor
  · rintro ⟨input, good⟩ i u v hu hv
    apply Classical.byContradiction
    intro h
    have lastU : latest hit rank u i := by
      intro j b x
      exact Nat.le_of_not_gt (fun gt => h ⟨j,b,Or.inl x,gt⟩)
    have lastV : latest hit rank v i := by
      intro j b x
      exact Nat.le_of_not_gt (fun gt => h ⟨j,b,Or.inr x,gt⟩)
    have bad := (good _ _ _ hu lastU).trans (good _ _ _ hv lastV).symm
    contradiction
  · classical
    intro law
    let left := fun i => ∃ u, hit u i false ∧ latest hit rank u i
    refine ⟨fun i => if left i then false else true, ?_⟩
    intro t i b touches last
    cases b with
    | false =>
      have l : left i := ⟨t, touches, last⟩
      simp [l]
    | true =>
      have r : ¬left i := by
        rintro ⟨u,hu,lu⟩
        obtain ⟨j,c,e,gt⟩ := law i u t hu touches
        exact Nat.not_lt.mpr (e.elim (lu j c) (last j c)) gt
      simp [r]

-- A head is touched on both ports and its premise on the false port only.
-- No preassigned port orientation can rescue a violation of its rule.
def encode (head : Term → Site) (premise : Term → Site → Prop) :
    Support Site Term :=
  fun t i b => i = head t ∨ (premise t i ∧ b = false)

theorem exact_encoding (head : Term → Site) (premise : Term → Site → Prop)
    (rank : Site → Nat) :
    compatible (encode head premise) rank ↔
    (∀ t, ∃ j, premise t j ∧ rank (head t) < rank j) := by
  constructor
  · intro good t
    have law := (ports_eliminated _ _).mp good
    obtain ⟨j,b,touch,gt⟩ :=
      law (head t) t t (Or.inl rfl) (Or.inl rfl)
    cases (touch.elim id id) with
    | inl eq =>
      rw [eq] at gt
      exact False.elim (Nat.lt_irrefl _ gt)
    | inr h => exact ⟨j,h.1,gt⟩
  · intro law
    refine ⟨fun _ => false, ?_⟩
    intro t i b touches last
    cases touches with
    | inr h => exact h.2
    | inl eq =>
      obtain ⟨j,mem,gt⟩ := law t
      have le := last j false (Or.inr ⟨mem,rfl⟩)
      rw [eq] at le
      exact False.elim (Nat.not_lt.mpr le gt)

#print axioms ports_eliminated
#print axioms exact_encoding

end UnorientedPorts
