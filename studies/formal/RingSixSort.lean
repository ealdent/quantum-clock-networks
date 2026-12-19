import Formal.RingSixPlace

/-!
Normalize a shortest link to 01, 02 or 03. The other two are at
least as long. Swapping them lets a triangular table cover all cases,
including three copies of the same link. No search procedure is trusted.
-/
noncomputable section
namespace RingSix
open RingGraph
open scoped Fin.CommRing

def arc (x : Link) : Z := min (x.1-x.2) (x.2-x.1)

def choices (t : Z) : List Link :=
  (if t = 1 then [(0,1),(0,5),(1,2),(2,3),(3,4),(4,5)] else []) ++
  (if t ≤ 2 then [(0,2),(0,4),(1,3),(1,5),(2,4),(3,5)] else []) ++ [(0,3),(1,4),(2,5)]

def sorted (x y : Z) : Link := (min x y,max x y)

theorem sorted_eq (x y : Z) : unordered (x,y) (sorted x y).1 (sorted x y).2 := by
  rcases le_total x y with h|h
  · exact .inl (Prod.ext (min_eq_left h).symm (max_eq_right h).symm)
  exact .inr (Prod.ext (max_eq_left h).symm (min_eq_right h).symm)

theorem sorted_mem : ∀ (x y t : Z), (t = 1 ∨ t = 2 ∨ t = 3) → t ≤ arc (x,y) →
    sorted x y ∈ choices t := by decide

theorem normalize : ∀ x y : Z, x ≠ y →
    (arc (x,y) = 1 ∨ arc (x,y) = 2 ∨ arc (x,y) = 3) ∧
    ∃ (d : Z) (r : Bool), unordered (x,y) (dihedral d r 0) (dihedral d r (arc (x,y))) := by decide

theorem arc_preserved : ∀ (d : Z) (r : Bool) (x y : Z),
    arc ((dihedral d r).symm x,(dihedral d r).symm y) = arc (x,y) := by decide

theorem admissible {t : Z} (ht : t = 1 ∨ t = 2 ∨ t = 3) (d : Z) (r : Bool)
    (q : Link) (h : t ≤ arc q) :
    ∃ a ∈ choices t, unordered q (dihedral d r a.1) (dihedral d r a.2) := by
  let x := (dihedral d r).symm q.1
  let y := (dihedral d r).symm q.2
  refine ⟨sorted x y,sorted_mem x y _ ht ((arc_preserved d r q.1 q.2).symm ▸ h),?_⟩
  simpa only [x,y,Equiv.apply_symm_apply,Prod.mk.eta] using (sorted_eq x y).map (dihedral d r)

def line (t : Z) (a : Link) : List Link → Prop
  | [] => True
  | b::s => Good ![(0,t),a,b] ∧ line t a s

def chartTable (t : Z) : List Link → Prop
  | [] => True
  | a::s => line t a (a::s) ∧ chartTable t s

theorem line.hit {t a s} (h : line t a s) (b : Link) (hb : b ∈ s) : Good ![(0,t),a,b] := by
  induction s with
  | nil => cases hb
  | cons x s ih =>
    rw [line] at h
    rcases List.mem_cons.mp hb with rfl|u
    · exact h.1
    exact ih h.2 u

theorem reverse_tail {x a b : Link} (g : Good ![x,a,b]) : Good ![x,b,a] := by
  apply g.move 0 false (Equiv.swap 1 2)
  intro i
  simp only [dihedral,Bool.false_eq_true,if_false,Equiv.coe_addRight,add_zero]
  fin_cases i <;> exact .inl rfl

theorem chartTable.hit {t s} (h : chartTable t s) (a b : Link) (ha : a ∈ s) (hb : b ∈ s) :
    Good ![(0,t),a,b] := by
  induction s with
  | nil => cases ha
  | cons x s ih =>
    rw [chartTable] at h
    rcases List.mem_cons.mp ha with rfl|u
    · exact h.1.hit b hb
    rcases List.mem_cons.mp hb with rfl|v
    · exact reverse_tail (h.1.hit a ha)
    exact ih h.2 u v

def CompleteTable := ∀ t, (t = 1 ∨ t = 2 ∨ t = 3) → chartTable t (choices t)

theorem CompleteTable.good (c : CompleteTable) (w : Wiring) (legal : ∀ j, (w j).1 ≠ (w j).2) :
    Good w := by
  obtain ⟨k,_,small⟩ := Finset.exists_min_image Finset.univ (arc ∘ w) Finset.univ_nonempty
  let p := Equiv.swap (0 : J) k
  have a (j : J) : arc (w k) ≤ arc (w (p j)) := small _ (Finset.mem_univ _)
  obtain ⟨h,d,r,z⟩ := normalize _ _ (legal k)
  obtain ⟨b,hb,v⟩ := admissible h d r _ (a 1)
  obtain ⟨u,hu,m⟩ := admissible h d r _ (a 2)
  apply Good.move ((c _ h).hit b u hb hu) d r p
  intro j
  rcases casesJ j with rfl|rfl|rfl
  · rw [show p 0 = k by simp [p]]
    exact z
  · exact v
  exact m

theorem no_layout (c : CompleteTable) {E : Type} [Fintype E] [Nonempty E] [DecidableEq E]
    (R : RingHaar.Ring E) (X : Links E J) (size : Fintype.card E = 6)
    (legal : ∀ j, (X j).1 ≠ (X j).2) : ¬Near (RingStation.basis R X) R := by
  obtain ⟨s,h⟩ := cycle_exists R size
  let w (i : J) := (s.symm (X i).1,s.symm (X i).2)
  apply c.good w (fun i => s.symm.injective.ne (legal i))
  exact ⟨s,h,Equiv.refl _,fun j => .inl (by simp [w])⟩

end RingSix
