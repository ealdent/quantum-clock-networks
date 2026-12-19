import Std

/-!
Zero sets of a nonnegative submodular function on a finite ground set.
Inputs are predicates on sites and a covering list of those sites. The
function takes values in an ordered commutative ring. Submodularity and
the zero values at the two endpoints are supplied, not derived from a
particular entropy expression.
-/
open Lean.Grind Std
namespace TightLattice

variable {V R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

abbrev Sites (V : Type) := V → Prop

def Tight (f : Sites V → R) (D : Sites V) : Prop := f D = 0

structure Bounds (f : Sites V → R) : Prop where
  nonnegative : ∀ D, 0 ≤ f D
  submodular : ∀ A B, f (fun x => A x ∧ B x) + f (fun x => A x ∨ B x) ≤ f A + f B
  empty : Tight f (fun _ => False)
  whole : Tight f (fun _ => True)

def Requires (f : Sites V → R) (u v : V) : Prop :=
  ∀ D, Tight f D → D v → D u

def Lower (f : Sites V → R) (D : Sites V) : Prop :=
  ∀ u v, Requires f u v → D v → D u

def Separated (f : Sites V → R) : Prop :=
  ∀ u v, Requires f u v → Requires f v u → u = v

variable {f : Sites V → R} {A B : Sites V} {u v w : V}

theorem closed (h : Bounds f) (a : Tight f A) (b : Tight f B) :
    Tight f (fun x => A x ∧ B x) ∧ Tight f (fun x => A x ∨ B x) := by
  have hs := h.submodular A B
  have hm := h.nonnegative (fun x => A x ∧ B x)
  have hj := h.nonnegative (fun x => A x ∨ B x)
  unfold Tight at *
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem refl (v : V) : Requires f v v :=
  fun _ _ p => p

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem trans (p : Requires f u v) (q : Requires f v w) : Requires f u w :=
  fun D ht hw => p D ht (q D ht hw)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem lower_of_tight (h : Tight f A) : Lower f A :=
  fun _ _ p hv => p A h hv

/-- Intersect enough witnesses to exclude every nonrequired member of L. -/
theorem meet_cover (h : Bounds f) (v : V) (L : List V) :
    ∃ D, Tight f D ∧ D v ∧ ∀ u ∈ L, D u → Requires f u v := by
  classical
  induction L with
  | nil => exact ⟨_, h.whole, trivial, by simp⟩
  | cons a L ih =>
    obtain ⟨D,hd,hv,dis⟩ := ih
    by_cases ha : Requires f a v
    · refine ⟨D,hd,hv,?_⟩
      rw [List.forall_mem_cons]
      exact ⟨fun _ => ha,dis⟩
    · unfold Requires at ha
      have witness : ∃ E, Tight f E ∧ E v ∧ ¬ E a := by
        apply Classical.byContradiction
        intro bad
        apply ha
        intro E t e
        exact Classical.byContradiction (fun na => bad ⟨E,t,e,na⟩)
      obtain ⟨E,he,ev,na⟩ := witness
      refine ⟨_,(closed h hd he).1,⟨hv,ev⟩,?_⟩
      rw [List.forall_mem_cons]
      exact ⟨fun u => False.elim (na u.2), fun x hx xd => dis x hx xd.1⟩

theorem principal (h : Bounds f) (L : List V) (cover : ∀ u, u ∈ L) (v : V) :
    Tight f (fun u => Requires f u v) := by
  obtain ⟨D,hd,hv,dis⟩ := meet_cover h v L
  have eq : (fun u => Requires f u v) = D := by
    funext u
    exact propext ⟨fun hu => hu D hd hv, dis u (cover u)⟩
  rw [eq]
  exact hd

/-- Cover a lower set by joining its members' principal lower sets. -/
theorem join_cover (h : Bounds f) (L : List V) (cover : ∀ u, u ∈ L)
    (ha : Lower f A) (J : List V) :
    ∃ D, Tight f D ∧ (∀ u, D u → A u) ∧ ∀ u ∈ J, A u → D u := by
  classical
  induction J with
  | nil => exact ⟨_,h.empty,fun _ p => False.elim p,by simp⟩
  | cons v J ih =>
    obtain ⟨D,hd,sub,includeJ⟩ := ih
    by_cases av : A v
    · refine ⟨_,(closed h hd (principal h L cover v)).2,?_,?_⟩
      · exact fun x hx => hx.elim (sub x) (fun p => ha x v p av)
      · rw [List.forall_mem_cons]
        exact ⟨fun _ => Or.inr (refl v), fun u hu au => Or.inl (includeJ u hu au)⟩
    · refine ⟨D,hd,sub,?_⟩
      rw [List.forall_mem_cons]
      exact ⟨fun p => False.elim (av p), includeJ⟩

theorem tight_iff_lower (h : Bounds f) (L : List V) (cover : ∀ u, u ∈ L) :
    Tight f A ↔ Lower f A := by
  refine ⟨lower_of_tight,fun ha => ?_⟩
  obtain ⟨D,hd,sub,inc⟩ := join_cover h L cover ha L
  have eq : A = D := funext fun u => propext ⟨inc u (cover u),sub u⟩
  exact eq.symm ▸ hd

theorem strict_past (h : Bounds f) (L : List V) (cover : ∀ u, u ∈ L)
    (sep : Separated f) (v : V) :
    Tight f (fun u => Requires f u v ∧ u ≠ v) := by
  apply (tight_iff_lower h L cover).2
  rintro x y p ⟨q,ne⟩
  refine ⟨trans p q,?_⟩
  rintro rfl
  exact ne (sep y x q p)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem pair_separation : Separated f ↔
    ∀ u v : V, u ≠ v → ∃ D, Tight f D ∧ ¬ (D u ↔ D v) := by
  classical
  constructor
  · intro sep a b ne
    apply Classical.byContradiction
    intro none
    have sameness (D) (t : Tight f D) : D a ↔ D b :=
      Classical.byContradiction fun n => none ⟨D,t,n⟩
    exact ne (sep a b (fun D t => (sameness D t).mpr)
      (fun D t => (sameness D t).mp))
  · intro pairs a b p q
    apply Classical.byContradiction
    intro ne
    obtain ⟨D,t,no⟩ := pairs a b ne
    exact no ⟨q D t,p D t⟩

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem min_missing (sep : Separated f) (A : Sites V) (J : List V)
    (v : V) (nv : ¬ A v) :
    ∃ x, ¬ A x ∧ ∀ y ∈ J, Requires f y x → ¬ A y → y = x := by
  classical
  induction J with
  | nil => exact ⟨v,nv,by simp⟩
  | cons a J ih =>
    obtain ⟨x,nx,hx⟩ := ih
    by_cases e : Requires f a x ∧ ¬ A a
    · refine ⟨a,e.2,?_⟩
      rw [List.forall_mem_cons]
      refine ⟨fun _ _ => rfl,?_⟩
      intro y hy p ny
      have eq := hx y hy (trans p e.1) ny
      subst y
      exact sep x a p e.1
    · refine ⟨x,nx,?_⟩
      rw [List.forall_mem_cons]
      exact ⟨fun p na => False.elim (e ⟨p,na⟩), hx⟩

theorem add_site (h : Bounds f) (L : List V) (cover : ∀ u, u ∈ L)
    (sep : Separated f) (a : Tight f A) (missing : ∃ v, ¬ A v) :
    ∃ v, ¬ A v ∧ Tight f (fun x => A x ∨ x = v) := by
  classical
  obtain ⟨b,nb⟩ := missing
  obtain ⟨v,nv,m⟩ := min_missing sep A L b nb
  refine ⟨v,nv,(tight_iff_lower h L cover).2 ?_⟩
  rintro x y p (ay|rfl)
  · exact Or.inl (p A a ay)
  · by_cases ax : A x
    · exact Or.inl ax
    · exact Or.inr (m x (cover x) p ax)

/-- An earliest-first chain, beginning at D and ending at the whole set.
Every intermediate prefix is tight, and repeated additions are disallowed. -/
def Chain (f : Sites V → R) : Sites V → List V → Prop
  | D, [] => Tight f D ∧ ∀ x, D x
  | D, x :: J => Tight f D ∧ ¬ D x ∧ Chain f (fun y => D y ∨ y = x) J

theorem extend (h : Bounds f) (L : List V) (cover : ∀ u, u ∈ L)
    (sep : Separated f) (A : Sites V) (a : Tight f A)
    (J : List V) (pending : ∀ x, ¬ A x → x ∈ J) :
    ∃ w, Chain f A w := by
  classical
  by_cases done : ∀ x, A x
  · exact ⟨[],a,done⟩
  · have missing : ∃ v, ¬ A v := by
      apply Classical.byContradiction
      intro e
      exact done fun x => Classical.byContradiction fun na => e ⟨x,na⟩
    obtain ⟨x,nx,t⟩ := add_site h L cover sep a missing
    have mem := pending x nx
    have pending' : ∀ y, ¬ (A y ∨ y = x) → y ∈ J.erase x := by
      intro y hy
      have ne : y ≠ x := fun e => hy (Or.inr e)
      have hy' := pending y (fun ay => hy (Or.inl ay))
      exact (List.mem_erase_of_ne ne).2 hy'
    obtain ⟨w,chain⟩ := extend h L cover sep _ t (J.erase x) pending'
    exact ⟨x :: w,a,nx,chain⟩
termination_by J.length
decreasing_by
  classical
  rw [List.length_erase_of_mem mem]
  have : 0 < J.length := List.length_pos_of_mem mem
  omega

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem chain_distinguishes (p : Requires f u v) (q : Requires f v u)
    (w : List V) (c : Chain f A w) (nu : ¬ A u) : u = v := by
  induction w generalizing A with
  | nil => exact False.elim (nu (c.2 u))
  | cons a w ih =>
    obtain ⟨ta,_,ch⟩ := c
    by_cases e : u = a
    · have t : Tight f (fun x => A x ∨ x = a) := by
        cases w with
        | nil => exact ch.1
        | cons => exact ch.1
      rcases q _ t (Or.inr e) with av|ev
      · exact False.elim (nu (p A ta av))
      · exact e.trans ev.symm
    · exact ih ch fun x => x.elim nu e

theorem chain_iff (h : Bounds f) (L : List V) (cover : ∀ u, u ∈ L) :
    (∃ w, Chain f (fun _ => False) w) ↔ Separated f := by
  constructor
  · rintro ⟨w,hw⟩ a b p q
    exact chain_distinguishes p q w hw (by simp)
  · exact fun sep => extend h L cover sep _ h.empty L (fun x _ => cover x)

#print axioms closed
#print axioms refl
#print axioms trans
#print axioms lower_of_tight
#print axioms meet_cover
#print axioms principal
#print axioms join_cover
#print axioms tight_iff_lower
#print axioms strict_past
#print axioms pair_separation
#print axioms min_missing
#print axioms add_site
#print axioms extend
#print axioms chain_distinguishes
#print axioms chain_iff
end TightLattice
