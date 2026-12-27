import Std
/-!
D1-D5 algebraic and combinatorial steps. No Hilbert-space library.
Operator identities are algebraic. PSD, spectral and generic rank facts,
and the correspondence with physical Choi matrices, are in the paper.
-/
open Lean.Grind Std
namespace Ports
section Blocks
variable {R : Type} [Ring R]

/-- X and Y are coefficient matrices, Xs,Ys stand for their adjoints.
Square padding is implicit if needed. -/
theorem disjoint_gram (X Y Xs Ys : R) (vanish : X * Ys = 0) :
    (Xs * X) * (Ys * Y) = 0 := by
  rw [Semiring.mul_assoc, ← Semiring.mul_assoc X, vanish]
  grind

/-- An orthogonal family of supports fixes the sum of the associated
density operators. -/
theorem absorb_sum (P Q R₁ R₂ : R) (p : P*R₁=R₁) (q : Q*R₂=R₂)
    (left : P*R₂=0) (right : Q*R₁=0) : (P+Q)*(R₁+R₂)=R₁+R₂ := by
  rw [Semiring.right_distrib, Semiring.left_distrib, Semiring.left_distrib, left, right, p, q]; grind


end Blocks

/-- Equal conditional rank s on an orthogonal frame of d columns
gives total support size d*s. -/
theorem rank_frame (d s r : Nat) (nonzero : 0 < s)
    (pack : d*s ≤ r) (small : r < 2*d) : s = 1 := by
  by_cases h : 2 ≤ s
  · have p := Nat.mul_le_mul_left d h
    omega
  · omega

/-- Any two distinct ports cost at least twice the minimum. -/
theorem rank_one_slot (a b d r : Nat) (ports : 2 ≤ d)
    (left : d ≤ a) (right : d ≤ b) (both : a*b ≤ r) :
    2*d ≤ r :=
  Nat.le_trans (Nat.mul_le_mul (Nat.le_trans ports left) right) both

/-- Low rank forces a common terminal site if every menu assignment
has a terminal site and the menus are independently selectable. -/
theorem common_terminal {L : Type} {M : L → Type}
    (terminal : ∀ i, M i → Prop)
    (h : ∀ f : (i : L) → M i, ∃ i, terminal i (f i)) :
    ∃ i, ∀ a, terminal i a := by
  classical
  apply Classical.byContradiction
  intro no
  have hv (i : L) : ∃ a, ¬ terminal i a := by
    apply Classical.byContradiction
    intro he
    exact no ⟨i,fun a => Classical.byContradiction fun p => he ⟨a,p⟩⟩
  obtain ⟨i,hi⟩ := h (fun i => Classical.choose (hv i))
  exact Classical.choose_spec (hv i) hi

section Packing
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

/-- For a fixed test vector e, each expectation g is bounded by ell times
the support weight w. If ell is a strict common upper bound below one,
the sum is strictly below one. -/
theorem frame_budget (l : F) (m : List (F × F))
    (h : ∀ p ∈ m, p.1 ≤ l * p.2) :
    (m.map Prod.fst).sum ≤ l * (m.map Prod.snd).sum := by
  induction m with
  | nil => simp; grind
  | cons p m ih =>
    have one := h p (by simp)
    have rem := ih (fun q hq => h q (by simp [hq]))
    simp only [List.map_cons,List.sum_cons]
    grind

theorem strict_frame (l : F) (m : List (F × F))
    (nl : 0 ≤ l) (sl : l < 1) (h : ∀ p ∈ m, p.1 ≤ l * p.2)
    (w : (m.map Prod.snd).sum ≤ 1) : (m.map Prod.fst).sum < 1 := by
  have h1 := frame_budget l m h
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left w nl
  grind

/-- Pointwise form of the near-saturation bound. Here w is a
support weight, g the expectation, ell the top eigenvalue, h the
conditional linear entropy. -/
theorem purity_cost (w g l h : F) (ng : 0 ≤ g) (nw : 0 ≤ w)
    (sl : l ≤ 1) (budget : g ≤ l*w) (gap : h ≤ 2*(1-l)) :
    g*h ≤ 2*(w-g) := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left gap ng
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right budget (show 0 ≤ 1-l by grind)
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left sl nw
  have h4 := OrderedRing.mul_le_mul_of_nonneg_right (show l*w ≤ w by grind)
    (show 0 ≤ 1-l by grind)
  grind
end Packing

/- Terms in a product expansion of the process matrix. Occ records
   nonidentity local factors. Active means the factor is perpendicular
   to the common incoming subalgebra. Only nonzero terms are included. -/
structure Terms (V M : Type) where
  occ : V → M → Prop
  active : V → M → Prop
  sits : ∀ i m, active i m → occ i m
namespace Terms
variable {V M : Type} (G : Terms V M)

def last (S : V → Prop) (i : V) :=
  ∀ m, (∀ j, G.occ j m → S j) → ¬ G.active i m

def serial : List V → Prop
  | [] => True
  | i::l => G.last (fun j => j ∈ i::l) i ∧ serial l

def forbidden {T : Type} (f : T → M) :=
  (∃ i t, G.occ i (f t)) ∧ ∀ i t, G.occ i (f t) → ∃ u, G.active i (f u)

theorem last_sub {S A : V → Prop} {i : V} (h : G.last S i)
    (sub : ∀ j, A j → S j) : G.last A i :=
  fun m hit => h m (fun j o => sub j (hit j o))

theorem safe {L : List V} (ok : G.serial L) {T : Type} (f : T → M)
    (all : ∀ i t, G.occ i (f t) → i ∈ L) : ¬ G.forbidden f := by
  intro fail
  induction L with
  | nil =>
    obtain ⟨i,t,h⟩ := fail.1
    exact List.not_mem_nil (all i t h)
  | cons i l ih =>
    rw [serial] at ok
    refine ih ok.2 ?_
    intro j t o
    rcases List.mem_cons.mp (all j t o) with eq | h
    · subst j
      obtain ⟨u,a⟩ := fail.2 i t o
      exact False.elim (ok.1 (f u) (fun j => all j u) a)
    · exact h

/-- If no lab can be removed then one witness per blocked lab suffices.
Pad unused positions by repetitions of one of the selected witnesses. -/
theorem peel (test : ∀ f : V → M, ¬ G.forbidden f)
    (S : V → Prop) (ne : ∃ i, S i) : ∃ i, S i ∧ G.last S i := by
  classical
  apply Classical.byContradiction
  intro no
  have pick (i : V) (hi : S i) : ∃ m, (∀ j, G.occ j m → S j) ∧ G.active i m := by
    apply Classical.byContradiction
    intro n
    exact no ⟨i,hi,fun m sub a => n ⟨m,sub,a⟩⟩
  obtain ⟨x,hx⟩ := ne
  let f (i : V) := if h : S i then Classical.choose (pick i h) else
    Classical.choose (pick x hx)
  have hit (i : V) (h : S i) : G.active i (f i) := by
    simp only [f,dif_pos h]
    exact (Classical.choose_spec (pick i h)).2
  have inside (i j : V) : G.occ j (f i) → S j := by
    unfold f
    split
    · next h => exact (Classical.choose_spec (pick i h)).1 j
    · exact (Classical.choose_spec (pick x hx)).1 j
  exact test f ⟨⟨x,x,G.sits _ _ (hit _ hx)⟩, fun i t h => ⟨i,hit i (inside t i h)⟩⟩

theorem build (test : ∀ f : V → M, ¬ G.forbidden f)
    (L : List V) : ∃ order, L.Perm order ∧ G.serial order := by
  classical
  suffices h : ∀ n : Nat, ∀ l : List V, l.length ≤ n →
      ∃ order, l.Perm order ∧ G.serial order from h L.length L (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro l le
    have empty : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    exact ⟨[],List.Perm.refl _,trivial⟩
  | succ n ih =>
    intro l le
    cases l with
    | nil => exact ⟨[],List.Perm.refl _,trivial⟩
    | cons i l =>
      obtain ⟨j,mem,h⟩ := G.peel test (fun x => x ∈ i::l) ⟨i,by simp⟩
      obtain ⟨s,p,t⟩ := ih ((i::l).erase j)
        (by rw [List.length_erase_of_mem mem]; omega)
      have perm := (List.perm_cons_erase mem).trans (p.cons j)
      exact ⟨j::s,perm,G.last_sub h (fun _ a => perm.symm.subset a),t⟩

theorem test_iff (L : List V) (all : ∀ i, i ∈ L) :
    (∀ f : V → M, ¬ G.forbidden f) ↔
    ∀ (T : Type) (f : T → M), ¬ G.forbidden f := by
  constructor
  · intro test T f
    obtain ⟨s,p,t⟩ := G.build test L
    exact G.safe t f (fun i _ _ => p.subset (all i))
  · exact fun h => h V

/-- Transitivity of activity transports a witness
from any vertex to a removable vertex. Thus no active term survives
the joint normalization test. Only transport of activity is
needed in this direction, so bijectivity need not be assumed here. -/
theorem transitive_silence (test : ∀ f : V → M, ¬ G.forbidden f)
    (trans : ∀ i j : V, ∃ a : V → V, ∃ b : M → M,
      a i = j ∧ ∀ u m, G.active u m → G.active (a u) (b m)) :
    ∀ i m, ¬ G.active i m := by
  intro i m hit
  obtain ⟨j,_,lastj⟩ := G.peel test (fun _ => True) ⟨i,trivial⟩
  obtain ⟨a,b,edge,h⟩ := trans i j
  have transported := h i m hit
  rw [edge] at transported
  exact lastj (b m) (fun _ _ => trivial) transported

/-- The D5 example uses an occupied factor at every site.
A violating product must select every outgoing index. -/
theorem sharp {T : Type} (f : T → V) (w : T) :
    (Terms.mk (fun (_ : V) (_ : V) => True) (fun i m => m = i)
      (fun _ _ _ => trivial)).forbidden f ↔ ∀ i, ∃ t, f t = i := by
  constructor
  · exact fun h i => h.2 i w trivial
  · exact fun h => ⟨⟨f w,w,trivial⟩,fun i _ _ => h i⟩
end Terms

#print axioms disjoint_gram
#print axioms absorb_sum
#print axioms rank_frame
#print axioms rank_one_slot
#print axioms common_terminal
#print axioms frame_budget
#print axioms strict_frame
#print axioms purity_cost
namespace Terms
#print axioms last_sub
#print axioms safe
#print axioms peel
#print axioms build
#print axioms test_iff
#print axioms transitive_silence
#print axioms sharp
end Terms
end Ports
