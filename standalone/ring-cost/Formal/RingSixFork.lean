import Formal.RingSixFan

/-!
At a putative crossing of the star measurement, one entire row and one
entire column of the dependence are small. Reading the other positions
at a mixed hub label forces a change of scale at an outside leaf.
-/
noncomputable section
namespace RingSix

section Coefficients
variable {e a b c x y z w : K}

theorem isolate_last (p : x + y + (z + w) = a) (q : x ≼ₛ e) (r : y ≼ₛ e)
    (s : z ≼ₛ e) (t : a ≼ₛ e) : w ≼ₛ e := by
  have v := (t.sub (q.add r)).sub s
  rwa [← p,add_sub_cancel_left,add_sub_cancel_left] at v

/-- Divide one mixed equation by the ordinary scale. -/
theorem isolate_tiny {a' b' c' x' y' : K}
    (ne : e ≠ 0) (p : x*a' + y*b' + (z*c' + w*x') = a*y')
    (hx : Tiny x) (hy : Tiny y) (hz : Tiny z) (hw : Tiny w)
    (q : a' ≍ₛ e) (r : b' ≍ₛ e) (s : c' ≍ₛ e) (t : x' ≍ₛ e)
    (u : y' ≍ₛ e) : Tiny a := by
  apply tiny_of_same ne u
  rw [← p,add_div,add_div,add_div,mul_div_assoc,mul_div_assoc,mul_div_assoc,mul_div_assoc]
  exact ((hx.mul q.low.div).add (hy.mul r.low.div)).add
    ((hz.mul s.low.div).add (hw.mul t.low.div))

variable {A B C : H → M K} {P Q R S X Y : M K}
theorem Equation.force (p : Equation A B C P Q R S X Y a b c)
    (t : Tiny e) (ne : e ≠ 0) (bx : MB X) (by' : MB Y) (bc : Bdd c)
    (big : (∃ i j, Strong (X i j)) ∨ (∃ i j, Strong (Y i j)) ∨ Strong c)
    (h k : H) (pa : Strong (A h 0 0)) (pb : Strong (B k 1 1))
    (fa : ∀ i j, A k i j ≼ₛ e) (fb : ∀ i j, B h i j ≼ₛ e)
    (ra : A h 0 1 ≼ₛ e) (rb : B k 0 1 ≼ₛ e)
    (ma : ∀ i j, A mid i j ≍ₛ e) (mb : ∀ i j, B mid i j ≍ₛ e)
    (mc : ∀ l i j, C l i j ≍ₛ e) :
    (∀ j, X 0 j ≼ₛ e) ∧ (∀ i, Y i 1 ≼ₛ e) ∧ (Strong (X 1 0) ∨ Strong (Y 1 0)) := by
  have u (j) : X 0 j ≼ₛ e :=
    (solve_first (p.identity h 0 j) (ra.right (bx 1 j))
      ((fb 0 j).left (by' 0 0)) ((fb 1 j).left (by' 0 1))
      ((mc _ _ _).low.left bc)).of_mul pa
  have v (i) : Y i 1 ≼ₛ e :=
    (isolate_last (p.identity k i 1) ((fa i 0).right (bx 0 1))
      ((fa i 1).right (bx 1 1)) (rb.left (by' i 0))
      ((mc _ _ _).low.left bc)).of_right pb
  refine ⟨u,v,?_⟩
  by_contra! d
  have ux := (bx 1 0).cases.resolve_right d.1
  have vy := (by' 1 0).cases.resolve_right d.2
  have tc : Tiny c :=
    isolate_tiny ne (a' := A mid 1 0) (b' := A mid 1 1)
      (by rw [mul_comm (X 0 0),mul_comm (X 1 0)]; exact p.identity _ _ _)
      ((u 0).tiny t) ux vy ((v 1).tiny t) (ma _ _) (ma _ _) (mb 0 0) (mb 1 0) (mc mid 1 0)
  have xi : Tiny (X 1 1) := by
    apply tiny_of_same ne (ma 1 1)
    have z := p.identity mid 1 1
    have k : X 1 1*A mid 1 1 = c*C mid 1 1 - (Y 1 0 * B mid 0 1 + Y 1 1 * B mid 1 1)
        - X 0 1 * A mid 1 0 := by rw [← z]; ring
    rw [k,sub_div,sub_div,add_div,mul_div_assoc,mul_div_assoc,mul_div_assoc,mul_div_assoc]
    exact ((tc.mul (mc _ _ _).low.div).sub ((vy.mul (mb _ _).low.div).add
      (((v _).tiny t).mul (mb _ _).low.div))).sub (((u _).tiny t).mul (ma _ _).low.div)
  have yi : Tiny (Y 0 0) := by
    apply tiny_of_same ne (mb 0 0)
    have z := p.identity mid 0 0
    have k : Y 0 0*B mid 0 0 = c*C mid 0 0 - (X 0 0*A mid 0 0+X 1 0*A mid 0 1)
        - Y 0 1 * B mid 1 0 := by rw [← z]; ring
    rw [k,sub_div,sub_div,add_div,mul_div_assoc,mul_div_assoc,mul_div_assoc,mul_div_assoc]
    exact ((tc.mul (mc _ _ _).low.div).sub ((((u _).tiny t).mul (ma _ _).low.div).add
      (ux.mul (ma _ _).low.div))).sub (((v _).tiny t).mul (mb _ _).low.div)
  rcases big with ⟨i,j,f⟩|⟨i,j,f⟩|f
  · rcases casesD i with rfl|rfl
    · exact f.not_tiny ((u _).tiny t)
    rcases casesD j with rfl|rfl
    · exact f.not_tiny ux
    · exact f.not_tiny xi
  · rcases casesD j with rfl|rfl
    · rcases casesD i with rfl|rfl
      · exact f.not_tiny yi
      · exact f.not_tiny vy
    · exact f.not_tiny ((v _).tiny t)
  · exact f.not_tiny tc
end Coefficients

def order (i : D) : V D := ![i,flip i]

def selection {k : Type*} (L : D → M k) (i j : D) : M k := fun a => L i (order j a)

def width (L : D → M K) (i : D) := wedge (L i i) (L i (flip i))

def Ends (e : K) (L : D → M K) := ∀ i, Rim e (L i i) (L i (flip i))

def Drop (e : K) (R : D → M K) (i j : D) := width R i ≼ₛ e ∧ Strong (width R j)

variable {e : K} {L R : D → M K} {G : Hub K} {W : D → D → V K}

theorem Ends.det_ne (h : Ends e L) (t : Tiny e) (ne : e ≠ 0) (i j) :
    det (selection L i j) ≠ 0 := by
  have n := ((h i).lower t ne).nz ne
  rcases either j i with rfl|hj
  · exact n
  · change wedge (L i j) (L i (flip j)) ≠ 0
    rw [hj,flip_flip,wedge_swap (L i i)]
    exact neg_ne_zero.mpr n

theorem Ends.entries (h : Ends e L) (t : Tiny e) (ne : e ≠ 0) (i) :
    VS (L i (flip i)) (width L i) := (h i).entries t ne

/-- The mixed input (i,1-i) forces one of two incompatible scale changes. -/
theorem fork (p : Peaks e (fan L R G W)) (l : Ends e L) (r : Ends e R) (i : D) :
    Drop e R i (flip i) ∨ Drop e L (flip i) i := by
  let j := flip i
  let T (s t : D) : H → M K := fun h a b => fan L R G W s t h (order i a) (order i b)
  obtain ⟨X,Y,a,b,c,m⟩ := equation (A := T i i) (B := T j j) (C := T i j)
    _ _ _ _ G (W i i) (W j j) (W i j)
    (l.det_ne p.small p.nz i i) (l.det_ne p.small p.nz j i)
    (r.det_ne p.small p.nz i i) (r.det_ne p.small p.nz j i)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  obtain ⟨X',Y',a',b',c',d,u,v,w,o⟩ := m.normalize
  have h : hh i ≠ hh j := fun z => (flip_ne i).symm (congrArg Prod.fst z)
  obtain ⟨f,g,k⟩ := d.force p.small p.nz u v w o (hh i) (hh j) (p.on i).top (p.on j).top
    (fun _ _ => ((p.on i).rest _ _ _ (fun z => h.symm z.1)).low)
    (fun _ _ => ((p.on j).rest _ _ _ (fun z => h z.1)).low)
    ((p.on i).col _ _).low ((p.on j).rest _ _ _ (fun z => (flip_ne i).symm z.2.1)).low
    (fun _ _ => (p.on i).mixed _ _) (fun _ _ => (p.on j).mixed _ _)
    (fun _ _ _ => p.off_order _ _ _ _)
  rcases k with k|k
  · left
    have t := rim_transfer p.small p.nz (r i) (r j) (f 0) k (f 1) (u 1 1)
      (c := a') (by rw [show flip j = i from flip_flip i]; exact d.right 0) (d.right 1)
    exact t
  · right
    apply rim_transfer p.small p.nz (l j) (l i) (g 1) k (g 0) (v 0 0) (c := b')
    · intro a
      rw [show flip j = i from flip_flip i,add_comm]
      exact d.left 1 a
    · intro a
      rw [show flip j = i from flip_flip i,add_comm]
      exact d.left 0 a

def BoundedHub (G : Hub K) := ∀ h i j, VB (G h i j)
def BoundedTwo (W : D → D → V K) := ∀ i j, VB (W i j)

theorem hub_bdd (g : BoundedHub G) (w : BoundedTwo W) (h t s) :
    MB (hub G h (W t s)) := fun i j => (g h i j).dot (w t s)

theorem right_rim (p : Peaks e (fan L R G W)) (l : ∀ i, MB (L i))
    (r : ∀ i, MB (R i)) (g : BoundedHub G) (w : BoundedTwo W) : Ends e R := by
  intro i
  apply (p.on i).right _ (r i)
    (fun h a => act (trn (hub G h (W i i))) (L i a))
  · exact fun h a => (hub_bdd g w h i i).trn.act (l i a)
  · intro h a b
    rw [fan,transpose,dot_comm]

theorem left_rim (p : Peaks e (fan L R G W)) (l : ∀ i, MB (L i))
    (r : ∀ i, MB (R i)) (g : BoundedHub G) (w : BoundedTwo W) : Ends e L := by
  intro i
  have q : Peak e i (fun h a b => fan L R G W i i h b a) :=
    ⟨(p.on i).top,fun h a b m => (p.on i).rest _ _ _ (fun v => m ⟨v.1,v.2.2,v.2.1⟩)⟩
  exact q.right _ (l i) (fun h b => act (hub G h (W i i)) (R i b))
    (fun h b => (hub_bdd g w h i i).act (r i b)) (fun _ _ _ => dot_comm _ _)

/-- No family of bounded scalar contractions of the three-link star has
    both corners of order one and all ordinary entries of one lower order. -/
theorem no_fan (p : Peaks e (fan L R G W)) (l : ∀ i, MB (L i))
    (r : ∀ i, MB (R i)) (g : BoundedHub G) (w : BoundedTwo W) : False := by
  have a := left_rim p l r g w
  have b := right_rim p l r g w
  have cross (i j) (u : width L i ≼ₛ e) (v : width R j ≼ₛ e) : False := by
    have x : VS (L i (flip i)) e := fun k => (a.entries p.small p.nz i k).trans u
    have y : VS (R j (flip j)) e := fun k => (b.entries p.small p.nz j k).trans v
    have s : VS (act (hub G mid (W i j)) (R j (flip j))) e :=
      fun k => (hub_bdd g w mid i j k).trn_mul y
    have f : fan L R G W i j mid (flip i) (flip j) ≍ₛ e := by
      by_cases d : i = j
      · subst j; exact (p.on i).mixed _ _
      exact p.off _ _ d _ _ _
    exact ((f.high.trans (x.dot s)).unit_or p.nz p.small.bdd).not_tiny p.small
  rcases fork p a b 0 with q|q <;> rcases fork p a b 1 with h|h
  · exact q.2.not_tiny (h.1.tiny p.small)
  · exact cross 0 0 h.1 q.1
  · exact cross 1 1 q.1 h.1
  · exact q.2.not_tiny (h.1.tiny p.small)

end RingSix
