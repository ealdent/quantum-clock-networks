import Formal.RingSixPlace
import Formal.RingSixTriangleGap

/-!
Read a chart directly from the physical basis. Reordering the two
sensing ports and masking the three auxiliary bits are local operations.
Five small incidence certificates suffice, independently of the names
of the actual stations or the direction of the ring.
-/
noncomputable section
namespace RingSix
open RingGraph RingStation
open scoped Fin.CommRing

def bitsBy (p : J ≃ J) : Bits ≃ Aux J where
  toFun y := fun i => ![y.1,y.2.1,y.2.2] (p.symm i)
  invFun f := (f (p 0),f (p 1),f (p 2))
  left_inv y := by simp
  right_inv f := by
    funext i
    obtain ⟨i,rfl⟩ := p.surjective i
    simp only [Equiv.symm_apply_apply]
    fin_cases i <;> rfl

theorem masked (p : J ≃ J) (f : Wiring) (i : Z) (y : Bits) (j : J) :
    bitsBy p (mask f i y) (p j) = if seesLink (f j) i then bitsBy p y (p j) else 0 := by
  simp only [bitsBy,Equiv.coe_fn_mk,Equiv.symm_apply_apply]
  fin_cases j <;> rfl

variable {E : Type} {R : RingHaar.Ring E} {X : Links E J} {g : Faces} {f w : Wiring}

theorem decode [Fintype E] [DecidableEq E] (e : Z ≃ E) (w : Word) (i : Z) :
    value (spell e w) (e i) = w i := by
  simp only [value,spell,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply]
  rcases casesD (w i) with h|h <;> simp [h]

theorem swap_ports [Fintype E] [DecidableEq E] {e : Z ≃ E} {i j : Z} {s : E}
    (h : unordered (s,R.next.symm s) (e i) (e j)) :
    ∃ d : H → H, ∀ w, (value (spell e w) s,value (spell e w) (R.next.symm s)) = d (w i,w j) := by
  rcases h with h|h
  · obtain ⟨a,b⟩ := Prod.mk.inj h
    refine ⟨id,fun w => ?_⟩
    rw [b,a,decode,decode]; rfl
  obtain ⟨a,b⟩ := Prod.mk.inj h
  refine ⟨Prod.swap,fun w => ?_⟩
  rw [b,a,decode,decode]; rfl

theorem port_chart [Fintype E] [DecidableEq E] (s e : Z ≃ E) (p : J ≃ J)
    (r : ∀ i, unordered (s i,R.next.symm (s i)) (e (g i).1) (e (g i).2))
    (b : ∀ j, unordered (X (p j)) (s (f j).1) (s (f j).2)) :
    Nonempty (Chart (RingStation.basis R X) g f) := by
  choose d hd using fun i => swap_ports (r i)
  refine ⟨s,e,bitsBy p,fun i a y => (d i a,bitsBy p y),?_⟩
  intro u y i
  apply Prod.ext
  · exact hd i u
  change (fun k => if hit X (s i) k then bitsBy p y k else 0) = bitsBy p (mask f i y)
  funext k
  obtain ⟨k,rfl⟩ := p.surjective k
  rw [masked]
  have m : hit X (s i) (p k) ↔ seesLink (f k) i := by
    rcases b k with h|h <;> simp [hit,h,seesLink,or_comm]
  simp only [m]

def FitsChart (w : Wiring) (g : Faces) (f : Wiring) (a b : Z ≃ Z) (p : J ≃ J) :=
  (∀ i, unordered (a i,a i-1) (b (g i).1) (b (g i).2)) ∧
  (∀ j, unordered (w (p j)) (a (f j).1) (a (f j).2))

instance (w : Wiring) (g : Faces) (f : Wiring) (a b : Z ≃ Z) (p : J ≃ J) :
    Decidable (FitsChart w g f a b p) := by unfold FitsChart; infer_instance

theorem Placed.chart [Fintype E] [DecidableEq E] (c : Placed R X w) (a b : Z ≃ Z)
    (p : J ≃ J) (h : FitsChart w g f a b p) :
    Nonempty (Chart (RingStation.basis R X) g f) := by
  obtain ⟨q⟩ := naming c.cyc
  exact port_chart (a.trans c.site) (b.trans q.edge) (p.trans c.idx)
    (fun i => (q.port (a i)).trans ((h.1 i).map q.edge))
    (fun j => (c.join (p j)).trans ((h.2 j).map c.site))

theorem tree_good (k : TreeKind) (a b : Z ≃ Z) (p : J ≃ J)
    (h : FitsChart w (treeFaces k) (treeWire k) a b p) : Good w := by
  intro E _ _ _ R X c
  obtain ⟨d⟩ := c.chart a b p h
  exact tree_gap d (align_basis R X)

theorem triangle_good (a b : Z ≃ Z) (p : J ≃ J) (h : FitsChart w triFaces triWire a b p) : Good w := by
  intro E _ _ _ R X c
  obtain ⟨d⟩ := c.chart a b p h
  exact alternating_gap d (align_basis R X)

def perm6 (a : Z → Z) (h : ∀ i j, a i = a j → i = j) : Z ≃ Z :=
  Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card a).mpr ⟨fun _ _ => h _ _,rfl⟩)

theorem star_ports : Good ![(0,2),(0,3),(0,4)] :=
  tree_good .star (perm6 ![2,0,3,4,1,5] (by decide)) (perm6 ![2,3,0,5,1,4] (by decide))
    (Equiv.swap 1 2) (by decide)

theorem chain_ports : Good ![(0,2),(0,3),(2,4)] :=
  tree_good .chain (perm6 ![2,0,3,4,1,5] (by decide)) (perm6 ![2,3,0,5,1,4] (by decide))
    (Equiv.swap 1 2) (by decide)

theorem straight_ports : Good ![(0,2),(0,3),(3,5)] :=
  tree_good .straight (perm6 ![2,0,3,5,1,4] (by decide)) (perm6 ![5,2,0,3,1,4] (by decide))
    (Equiv.refl _) (by decide)

theorem crossed_ports : Good ![(0,2),(0,3),(2,5)] :=
  tree_good .crossed (perm6 ![3,0,2,5,1,4] (by decide)) (perm6 ![5,2,0,1,3,4] (by decide))
    (Equiv.swap 0 1) (by decide)

theorem alternating_ports : Good ![(0,2),(0,4),(2,4)] :=
  triangle_good (perm6 ![0,4,2,5,3,1] (by decide)) (perm6 ![0,5,4,3,2,1] (by decide))
    (Equiv.refl _) (by decide)

end RingSix
