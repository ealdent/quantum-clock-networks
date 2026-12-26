import Formal.RingSixChart
import Formal.RingSixBridge

/-!
The four tree geometries in local coordinates. Roles 0 through 3 are
assisted. Roles 4 and 5 each supply a two-bit scalar. The tables below
are obtained by expanding the sum over the eight Bell strings.
-/
noncomputable section
namespace RingSix

inductive TreeKind
  | star
  | chain
  | straight
  | crossed
deriving DecidableEq, Fintype

open TreeKind

def treeKey (t s : D) (h : H) (a b : D) : Word := ![t,s,h.1,h.2,a,b]
def treeFaces : TreeKind → Faces
  | TreeKind.star | chain => ![(0,4),(2,3),(0,1),(1,5),(2,4),(3,5)]
  | straight => ![(1,4),(0,2),(1,3),(0,5),(2,4),(3,5)]
  | crossed => ![(1,4),(0,2),(1,3),(0,5),(2,3),(4,5)]
def treeWire : TreeKind → Wiring
  | TreeKind.star => ![(0,1),(1,3),(1,2)]
  | chain => ![(0,1),(0,3),(1,2)]
  | straight | crossed => ![(0,1),(1,2),(2,3)]

def treeCover (k : TreeKind) : Shelter (treeFaces k) (treeWire k) where
  keep := ![false,false,false,false,true,true]
  key := ![1,0,0,0,0,0]
  reg := by
    intro a h
    have p : (1:D) = a := congrFun h 0
    have q : (0:D) = a := congrFun h 1
    exact one_ne_zero (p.trans q.symm)
  dry := by
    intro i h b
    fin_cases i <;> first | contradiction | cases k <;> rfl

theorem tree_solid (i) : treeKey i i (hh i) i i = solid i := by
  funext j; fin_cases j <;> rfl

theorem tree_mixed {t s h a b} (n : ¬(s = t ∧ h = hh t ∧ a = t ∧ b = t)) :
    mixed (treeKey t s h a b) := by
  intro i d
  have e : t = i := congrFun d 0
  subst i
  exact n ⟨congrFun d 1,Prod.ext (congrFun d 2) (congrFun d 3),congrFun d 4,congrFun d 5⟩

section Algebra
variable {k : Type} [Field k] (v : Roll k)

def firstTree : D → M k := fun t a u => v 0 (t,a) (u,0,0)
def lastTree : D → M k := fun s b w => v 3 (s,b) (0,w,0)
def midTree : D → D → V k := fun t s z => v 2 (t,s) (0,0,z)
def starTree : Hub k := fun h u w z => v 1 h (u,w,z)
def poleTree : H → M k := fun h u z => v 1 h (u,0,z)
def bendTree : Bend k := fun t a u w => v 0 (t,a) (u,w,0)
def firstCross : Bend k := fun t x u w => v 1 (t,x) (u,w,0)
def lastCross : Bend k := fun s y w z => v 2 (s,y) (0,w,z)
def endCross : D → M k := fun t b z => v 3 (t,b) (0,0,z)
def partP : M k := fun a b => v 4 (a,b) nilBits
def partQ : M k := fun a b => v 5 (a,b) nilBits

def trunk : TreeKind → Table k
  | TreeKind.star => fan (firstTree v) (lastTree v) (starTree v) (midTree v)
  | chain => path (poleTree v) (midTree v) (bendTree v) (lastTree v)
  | straight | crossed => bridge (firstTree v) (endCross v) (firstCross v) (lastCross v)

def tails (t : TreeKind) (P Q : M k) : Table k :=
  fun _ _ h a b => if t = crossed then P h.1 h.2 * Q a b else P h.1 a * Q h.2 b

def extract (s : TreeKind) (v : Roll k) (t p : D) (h : H) (a b : D) (u w z : D) :=
  match s with
  | TreeKind.star => firstTree v t a u * starTree v h u w z * midTree v t p z * lastTree v p b w
  | chain => bendTree v t a u w * poleTree v h u z * midTree v t p z * lastTree v p b w
  | straight | crossed => firstTree v p a u * firstCross v t h.1 u w * lastCross v p h.2 w z * endCross v t b z

theorem sum_extract (s : TreeKind) (t p : D) (h : H) (a b : D) :
    (∑ u, ∑ w, ∑ z, extract s v t p h a b u w z) = trunk v s t p h a b := by
  cases s <;>
    simp only [D,Fin.sum_univ_two,extract,trunk,fan,path,bridge,dot,act,hub,pencil,mm,trn] <;> ring

theorem total_tree (s : TreeKind) (t p : D) (h : H) (a b : D) :
    totalSix v (treeWire s) (face (treeFaces s) (treeKey t p h a b)) =
      trunk v s t p h a b * tails s (partP v) (partQ v) t p h a b := by
  rw [← sum_extract]
  unfold totalSix
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro z _
  rw [mul_assoc]
  cases s <;> rfl

theorem frozen_tree (s : TreeKind) (t p : D) (h : H) (a b : D) :
    totalSix v (treeWire s) (Chart.freeze (treeCover s) (treeKey t p h a b)) =
      trunk v s t p h a b * (partP v 0 0 * partQ v 0 0) := by
  rw [← sum_extract]
  unfold totalSix
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro z _
  rw [mul_assoc]
  cases s <;> rfl

theorem tails_corner (s : TreeKind) (i) : tails s (partP v) (partQ v) i i (hh i) i i =
    partP v i i * partQ v i i := by unfold tails hh; split <;> rfl

end Algebra

theorem trunk_bdd {v : Roll K} (b : ∀ i h f, Bdd (v i h f)) (s : TreeKind)
    (i j h a c) : Bdd (trunk v s i j h a c) := by
  rw [← sum_extract]
  apply Bdd.sum
  intro u _
  apply Bdd.sum
  intro w _
  apply Bdd.sum
  intro z _
  cases s <;> exact (((b _ _ _).mul (b _ _ _)).mul (b _ _ _)).mul (b _ _ _)

theorem trunk_peaks {v : Roll K} (b : ∀ i h f, Bdd (v i h f)) (s : TreeKind)
    {e : K} (p : Peaks e (trunk v s)) : False := by
  cases s
  · exact no_fan (L := firstTree v) (R := lastTree v) (G := starTree v) (W := midTree v)
      p (fun _ _ _ => b _ _ _) (fun _ _ _ => b _ _ _) (fun _ _ _ _ => b _ _ _)
      (fun _ _ _ => b _ _ _)
  · exact no_path (U := poleTree v) (W := midTree v) (N := bendTree v) (R := lastTree v)
      p (fun _ _ _ => b _ _ _) (fun _ _ _ => b _ _ _) (fun _ _ _ _ => b _ _ _)
      (fun _ _ _ => b _ _ _)
  · exact no_bridge (L := firstTree v) (R := endCross v) (U := firstCross v) (V := lastCross v) p
  · exact no_bridge (L := firstTree v) (R := endCross v) (U := firstCross v) (V := lastCross v) p

end RingSix
