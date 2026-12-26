import Formal.ClockUniversalEquivalent

/-!
A source setting joins all the labels in its support.
Use the resulting equivalence relation on each wire and
choose one label per component to report.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {I : Type} {d : ℕ} [NeZero d] (α β : I → Source d)

def supportEdge (x y : ZMod d) := ∃ j, α j x ≠ 0 ∧ α j y ≠ 0
def groups : Setoid (ZMod d) :=
  ⟨Relation.EqvGen (supportEdge α),Relation.EqvGen.is_equivalence _⟩
def rep (x : ZMod d) := (Quotient.mk (groups α) x).out
def components := univ.image (rep α)
def report (p : Choice d) := (rep α p.1,rep β p.2)
def classes := (components α) ×ˢ (components β)

omit [NeZero d] in
theorem propagate {D : Type} (f : ZMod d → D)
    (a : ∀ j x y, α j x ≠ 0 → α j y ≠ 0 → f x = f y)
    (x y : ZMod d) (h : Relation.EqvGen (supportEdge α) x y) : f x = f y := by
  induction h with
  | rel x y e => obtain ⟨j,b,c⟩ := e;exact a j x y b c
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h g => exact h.trans g

omit [NeZero d] in
theorem grouping {D : Type} (f : ZMod d → D)
    (a : ∀ j x y, α j x ≠ 0 → α j y ≠ 0 → f x = f y)
    (x : ZMod d) : f (rep α x) = f x :=
  propagate α f a _ _ (Quotient.mk_out (s:=groups α) x)

omit [NeZero d] in
theorem same_rep (j : I) (x y : ZMod d) (a : α j x ≠ 0) (b : α j y ≠ 0) :
    rep α x = rep α y :=
  congrArg Quotient.out (Quotient.sound (s:=groups α)
    (Relation.EqvGen.rel x y ⟨j,a,b⟩))

theorem representative (x : ZMod d) : x ∈ components α ↔ rep α x = x := by
  constructor
  · intro h
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact grouping α (rep α) (same_rep α) v
  intro h
  exact mem_image.mpr ⟨x,mem_univ _,h⟩

theorem representative_pair (p : Choice d) : p ∈ classes α β ↔ report α β p=p := by
  rw [classes,mem_product,representative,representative,Prod.ext_iff]
  rfl

theorem covers (p : Choice d) : report α β p ∈ classes α β :=
  mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _)⟩

end ClockNetwork.Universal
