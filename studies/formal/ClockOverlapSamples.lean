import Formal.ClockOverlapSyndrome

/-! A local relation can branch, erase, or leave a value unused.
Seven small ring tests already force the entire two-symbol relation.
There is no assumption of transport by a function or a permutation. -/
namespace ClockNetwork.Overlap.Wire
variable {X : Type}

abbrev Rel (X : Type) := X → X → Prop
def two (A B : Rel X) := ∃ x y, A x y ∧ B y x
def three (A B C : Rel X) := ∃ x y z, A x y ∧ B y z ∧ C z x
def four (A B C D : Rel X) := ∃ x y z w, A x y ∧ B y z ∧ C z w ∧ D w x

structure Samples (A B C D : Rel X) : Prop where
  bc : ¬ two B C
  bbc : three B B C
  dbb : ¬ three D B B
  ddc : three D D C
  ad : ¬ two A D
  abad : four A B A D
  cbcd : four C B C D

theorem at_least_two {A B C D : Rel X} (k : Samples A B C D) : Nontrivial X := by
  obtain ⟨x,y,z,a,b,c⟩ := k.bbc
  exact ⟨x,y,fun e => k.bc ⟨y,z,b,e ▸ c⟩⟩

variable {A B C D : Rel Bool}

private theorem swap {x y z : Bool} (r : B x y) (s : B y z) (a : x ≠ y) (b : y ≠ z)
    (u v : Bool) (ne : u ≠ v) : B u v := by
  cases x <;> cases y <;> cases z <;> cases u <;> cases v <;>
    first | exact r | exact s | exact (ne rfl).elim | exact (a rfl).elim | exact (b rfl).elim

private theorem diagonal (h : ∀ x y, A x y → x = y) (t : four A B A D)
    (d : ∀ x, ¬ D x x) (u v : Bool) : A u v ↔ u = v := by
  obtain ⟨x,y,z,w,a,_,c,e⟩ := t
  obtain rfl := h _ _ a
  obtain rfl := h _ _ c
  have ne : z ≠ x := fun t => d _ (t ▸ e)
  refine ⟨h _ _,?_⟩
  rintro rfl
  cases x <;> cases z <;> cases u <;> first | exact a | exact c | exact (ne rfl).elim

/-- A and C must be equality, B and D must be inequality. -/
theorem forced_table (k : Samples A B C D) :
    (∀ x y, A x y ↔ x = y) ∧ (∀ x y, B x y ↔ x ≠ y) ∧
    (∀ x y, C x y ↔ x = y) ∧ (∀ x y, D x y ↔ x ≠ y) := by
  have b (u v : Bool) (ne : u ≠ v) : B u v := by
    obtain ⟨x,y,z,p,q,r⟩ := k.bbc
    exact swap p q (fun e => k.bc ⟨y,z,q,e ▸ r⟩) (fun e => k.bc ⟨x,y,p,e.symm ▸ r⟩) u v ne
  have c (u v : Bool) (e : C u v) : u = v := by
    by_contra ne
    exact k.bc ⟨v,u,b v u (Ne.symm ne),e⟩
  have d (u : Bool) (e : D u u) : False :=
    k.dbb ⟨u,u,!u,e,b u (!u) (by cases u <;> decide),b (!u) u (by cases u <;> decide)⟩
  have dd (u v : Bool) : D u v ↔ u ≠ v := by
    refine ⟨fun e eq => d _ (eq ▸ e),?_⟩
    obtain ⟨_,_,_,p,q,_⟩ := k.ddc
    exact swap p q (fun e => d _ (e ▸ p)) (fun e => d _ (e ▸ q)) u v
  have a (u v : Bool) (e : A u v) : u = v := by
    by_contra ne
    exact k.ad ⟨u,v,e,(dd _ _).mpr (Ne.symm ne)⟩
  have cc := diagonal c k.cbcd d
  refine ⟨diagonal a k.abad d,?_,cc,dd⟩
  exact fun u v => ⟨fun h e => k.bc ⟨u,v,h,(cc _ _).mpr e.symm⟩,b u v⟩

end ClockNetwork.Overlap.Wire
