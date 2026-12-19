import Formal.RingSixChart
import Formal.RingUncovered

/-!
Place three indexed links on an arbitrary six-cycle. Name the stations
in either cyclic order and name each sensing edge by its first station
in that order. The two incident bits may then arrive in either order at
a physical port. The Bell indices may also be permuted independently.
-/
noncomputable section
namespace RingSix
open RingGraph RingStation RingObservation RingProduct RingWiring
open scoped Fin.CommRing

def unordered {α : Type} (x : α × α) (a b : α) := x = (a,b) ∨ x = (b,a)

instance {α : Type} [DecidableEq α] (x : α × α) (a b : α) : Decidable (unordered x a b) := by
  unfold unordered; infer_instance

theorem unordered.symm {α : Type} {x : α × α} {a b : α} (h : unordered x a b) :
    unordered x b a := Or.symm h

theorem unordered.map {α β : Type} {x : α × α} {a b : α} (h : unordered x a b) (f : α → β) :
    unordered (f x.1,f x.2) (f a) (f b) := by
  rcases h with rfl|rfl
  · exact .inl rfl
  · exact .inr rfl

theorem unordered.trans {α : Type} {x y : α × α} {a b : α} (h : unordered x y.1 y.2)
    (t : unordered y a b) : unordered x a b := by
  rcases t with rfl|rfl
  · exact h
  exact h.symm

def Cycle {E : Type} (R : RingHaar.Ring E) (f : Z ≃ E) :=
  (∀ i, R.next (f i) = f (i+1)) ∨ (∀ i, R.next (f (i+1)) = f i)

theorem cycle_exists {E : Type} [Fintype E] [Nonempty E] (R : RingHaar.Ring E)
    (size : Fintype.card E = 6) : ∃ f, Cycle R f := by
  let a := Classical.arbitrary E
  let g (i : Z) := R.next^[i.val] a
  have sep (i j : Z) (ij : i < j) : g i ≠ g j := by
    have h : i.val < j.val := ij
    have e : g j = R.next^[j.val-i.val] (g i) := by
      unfold g
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel h.le]
    rw [e]
    exact distinct R _ (by omega) (by omega)
  have inj : Function.Injective g := by
    intro i j h
    exact le_antisymm (le_of_not_gt fun d => sep j i d h.symm) (le_of_not_gt fun d => sep i j d h)
  let f : Z ≃ E := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,by simp [Z,size]⟩)
  have step (i : Fin 5) : R.next (f i.castSucc) = f i.succ :=
    (Function.iterate_succ_apply' R.next i.val a).symm
  have close : R.next (f 5) = f 0 := by
    obtain ⟨j,h⟩ := f.surjective (R.next (f 5))
    cases j using Fin.cases with
    | zero => exact h.symm
    | succ j =>
      have bad := f.injective (R.next.injective ((step j).trans h))
      have : j.val = 5 := congrArg Fin.val bad
      omega
  refine ⟨f,Or.inl ?_⟩
  intro i
  fin_cases i
  · exact step 0
  · exact step 1
  · exact step 2
  · exact step 3
  · exact step 4
  exact close

variable {E : Type} {R : RingHaar.Ring E} {X : Links E J} {w v : Wiring}

structure Placed (R : RingHaar.Ring E) (X : Links E J) (w : Wiring) where
  site : Z ≃ E
  cyc : Cycle R site
  idx : J ≃ J
  join : ∀ j, unordered (X (idx j)) (site (w j).1) (site (w j).2)

structure Naming (R : RingHaar.Ring E) (f : Z ≃ E) where
  edge : Z ≃ E
  path : ∀ i, unordered (edge i,R.next (edge i)) (f i) (f (i+1))
  port : ∀ i, unordered (f i,R.next.symm (f i)) (edge i) (edge (i-1))

theorem naming {f : Z ≃ E} (c : Cycle R f) : Nonempty (Naming R f) := by
  rcases c with h|h
  · refine ⟨f,fun i => .inl (Prod.ext rfl (h i)),fun i => .inl (Prod.ext rfl ?_)⟩
    rw [R.next.symm_apply_eq,h,sub_add_cancel]
  refine ⟨(Equiv.addRight 1).trans f,fun i => .inr (Prod.ext rfl (h i)),fun i => .inr ?_⟩
  simp only [Equiv.trans_apply,Equiv.coe_addRight,sub_add_cancel,Prod.mk.injEq,true_and]
  rw [R.next.symm_apply_eq,h]

def Good (w : Wiring) := ∀ {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
  {R : RingHaar.Ring E} {X : Links E J}, Placed R X w → ¬Near (RingStation.basis R X) R

def dihedral (d : Z) (r : Bool) : Z ≃ Z :=
  if r then Equiv.subLeft d else Equiv.addRight d

theorem Cycle.reindex {f : Z ≃ E} (h : Cycle R f) (d : Z) (r : Bool) :
    Cycle R ((dihedral d r).trans f) := by
  have refl (i : Z) : d - (i + 1) + 1 = d - i := by abel
  have rot (i : Z) : i + 1 + d = i + d + 1 := by abel
  cases r <;> rcases h with h|h
  · left; intro i; change R.next (f (i+d)) = f (i+1+d); rw [h,rot]
  · right; intro i; change R.next (f (i+1+d)) = f (i+d); rw [rot,h]
  · right; intro i; change R.next (f (d-(i+1))) = f (d-i); rw [h,refl]
  · left; intro i; change R.next (f (d-i)) = f (d-(i+1))
    exact (congrArg (R.next ∘ f) (refl i).symm).trans (h _)

theorem Good.move (g : Good v) (d : Z) (r : Bool) (p : J ≃ J)
    (h : ∀ j, unordered (w (p j)) (dihedral d r (v j).1) (dihedral d r (v j).2)) : Good w := by
  intro E _ _ _ R X c
  exact g ⟨_,c.cyc.reindex d r,p.trans c.idx,
    fun j => (c.join (p j)).trans ((h j).map c.site)⟩

theorem Placed.size [Fintype E] (p : Placed R X w) : Fintype.card E = 6 := by
  rw [← Fintype.card_congr p.site,Fintype.card_fin]

theorem align_basis [Fintype E] [DecidableEq E] (R : RingHaar.Ring E) (X : Links E J) :
    CanAlign (RingStation.basis R X) := by
  intro v U d
  refine ⟨RingParity.phaseRow v U d,fun w => ?_⟩
  have p : 0 < coeff (Aux J) := by unfold coeff; positivity
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr p.ne')
  rw [mul_left_comm (↑(coeff (Aux J)) : ℂ) _ (ray v _)]
  exact congrFun (RingParity.align_signal R X v U d).symm w

end RingSix
