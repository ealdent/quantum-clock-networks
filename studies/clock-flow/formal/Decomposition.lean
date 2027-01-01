import ClockFlow.Blocks

/-! The two repairs yield the same five-piece transfer problem.
Empty pieces are allowed here and removed by strictness of the score. -/
noncomputable section
namespace ClockFlow.Envelope
open Finset
variable {P : Type*} {S : Matrix P P ℝ} {r : P → ℝ}

theorem total_order (s : Census.Signs S) (c : ¬Cyclic S) :
    IsStrictTotalOrder P (fun i j => S i j = 1) where
  irrefl i h := by change S i i = 1 at h; rw [s.diag] at h; norm_num at h
  trichotomous i j := by
    by_cases ij : i=j
    · exact Or.inr (Or.inl ij)
    rcases s.values i j ij with p|p
    · exact Or.inl p
    exact Or.inr (Or.inr (show S j i = 1 by rw [s.skew j i,p,neg_neg]))
  trans i j k hij hjk := by
    have a : S i j = 1 := hij
    have b : S j k = 1 := hjk
    have ne : i ≠ k := by rintro rfl; rw [s.skew j i,a] at b; norm_num at b
    rcases s.values i k ne with p|p
    · exact p
    exact False.elim (c ⟨i,j,k,a,b,by rw [s.skew k i,p,neg_neg]⟩)

theorem transfers_of_order [LinearOrder P] (s : Census.Signs S) (A : Finset P)
    (h : ∀ i ∈ A, ∀ j ∈ A, i < j → S i j = 1) : OrderedTransfer r S A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with e|ne
    · subst A; exact empty_transfer
    obtain ⟨i,hi,m⟩ := A.exists_min_image id ne
    have t := ih (A.erase i) (erase_ssubset hi)
      (fun j hj k hk => h j (mem_of_mem_erase hj) k (mem_of_mem_erase hk))
    have b : Before S {i} (A.erase i) := by
      intro k hk j hj
      rw [mem_singleton.mp hk]
      obtain ⟨nji,a⟩ := mem_erase.mp hj
      exact h i hi j a (lt_of_le_of_ne (m j a) nji.symm)
    have q := (singleton_transfer s i).series t s b
    rwa [singleton_union,insert_erase hi] at q

variable [Fintype P] [DecidableEq P]

def Form (r : P → ℝ) (S : Matrix P P ℝ) :=
  ∃ L A B C R, L ∪ (A ∪ B ∪ C) ∪ R = (univ : Finset P) ∧ Blocks S L A B C R ∧
    OrderedTransfer r S L ∧ OrderedTransfer r S A ∧ OrderedTransfer r S B ∧
    OrderedTransfer r S C ∧ OrderedTransfer r S R

theorem switch_form (s : Census.Signs S) (i : P) (c : ¬Cyclic (switch S i)) :
    Form r S := by
  classical
  let rel := fun j k => switch S i j k = 1
  letI : IsStrictTotalOrder P rel := total_order (switch_signs s i) c
  letI : LinearOrder P := linearOrderOfSTO rel
  have f (j k : P) (lt : j < k) : (if j=i ∨ k=i then -S j k else S j k) = 1 := lt
  let B := univ.filter fun j => j < i
  let C := univ.filter fun j => i < j
  have a (j k : P) (lt : j < k) (ji : j ≠ i) (ki : k ≠ i) : S j k = 1 := by
    simpa [ji,ki] using f j k lt
  refine ⟨∅,{i},B,C,∅,?_,?_,empty_transfer,singleton_transfer s i,?_,?_,empty_transfer⟩
  · ext j
    simp [B,C]
    grind
  · constructor
    · simp [Before]
    · simp [Before]
    · intro j hj k hk
      rw [mem_singleton.mp hj,s.skew]
      simpa using f k i (mem_filter.mp hk).2
    · intro j hj k hk
      have x := (mem_filter.mp hj).2
      have y := (mem_filter.mp hk).2
      exact a j k (lt_trans x y) x.ne y.ne'
    · intro j hj k hk
      rw [mem_singleton.mp hk,s.skew]
      simpa using f i j (mem_filter.mp hj).2
  · exact transfers_of_order s B fun j hj k hk lt =>
      a j k lt (mem_filter.mp hj).2.ne (mem_filter.mp hk).2.ne
  · exact transfers_of_order s C fun j hj k hk lt =>
      a j k lt (mem_filter.mp hj).2.ne' (mem_filter.mp hk).2.ne'

theorem flip_form (s : Census.Signs S) {i j : P} (ij : S i j = 1)
    (c : ¬Cyclic (flip S i j)) : Form r S := by
  classical
  let rel := fun k l => flip S i j k l = 1
  letI : IsStrictTotalOrder P rel := total_order (flip_signs s i j) c
  letI : LinearOrder P := linearOrderOfSTO rel
  have ji : j < i := show flip S i j j i = 1 by simp [flip,s.skew j i,ij]
  have a (k l : P) (lt : k < l) (avoid : ¬ (k=j ∧ l=i)) : S k l = 1 := by
    have f : flip S i j k l = 1 := lt
    have no : ¬ (k=i ∧ l=j) := by rintro ⟨rfl,rfl⟩; exact lt_asymm lt ji
    simpa [flip,avoid,no] using f
  let L := univ.filter fun k => k < j
  let B := univ.filter fun k => j < k ∧ k < i
  let R := univ.filter fun k => i < k
  refine ⟨L,{j},B,{i},R,?_,?_,?_,singleton_transfer s j,?_,singleton_transfer s i,?_⟩
  · ext k
    simp only [L,B,R,mem_union,mem_singleton,mem_filter,mem_univ,true_and,iff_true]
    rcases lt_trichotomy k j with h|h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl (Or.inl h)))
    rcases lt_trichotomy k i with f|f|f
    · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨h,f⟩)))
    · exact Or.inl (Or.inr (Or.inr f))
    · exact Or.inr f
  · constructor
    · intro k hk l hl
      have kj := (mem_filter.mp hk).2
      refine a k l ?_ (fun e => kj.ne e.1)
      simp only [B,mem_union,mem_singleton,mem_filter,mem_univ,true_and] at hl
      rcases hl with ((rfl | ⟨e,_⟩) | rfl)
      · exact kj
      · exact lt_trans kj e
      · exact lt_trans kj ji
    · intro k hk l hl
      have il := (mem_filter.mp hl).2
      refine a k l ?_ (fun e => il.ne' e.2)
      simp only [L,B,mem_union,mem_singleton,mem_filter,mem_univ,true_and] at hk
      rcases hk with (e | ((rfl | ⟨_,e⟩) | rfl))
      · exact lt_trans e (lt_trans ji il)
      · exact lt_trans ji il
      · exact lt_trans e il
      · exact il
    · intro k hk l hl
      rw [mem_singleton.mp hk]
      have e := (mem_filter.mp hl).2
      exact a j l e.1 fun f => e.2.ne f.2
    · intro k hk l hl
      rw [mem_singleton.mp hl]
      have e := (mem_filter.mp hk).2
      exact a k i e.2 fun f => e.1.ne' f.1
    · simpa [Before] using ij
  · apply transfers_of_order s L
    intro k hk l _ lt
    exact a k l lt fun e => (mem_filter.mp hk).2.ne e.1
  · apply transfers_of_order s B
    intro k hk l _ lt
    exact a k l lt fun e => (mem_filter.mp hk).2.1.ne' e.1
  · apply transfers_of_order s R
    intro k _ l hl lt
    exact a k l lt fun e => (mem_filter.mp hl).2.ne' e.2

theorem rival_form (h : Safe r) (s : Census.Signs S) {x} (v : Responds r S x)
    (cyc : Cyclic S) (best : Rival r S x) : Form r S := by
  rcases rival_repair h s v cyc best with ⟨i,a⟩|⟨i,j,ij,a⟩
  · exact switch_form s i a
  exact flip_form s ij a

end ClockFlow.Envelope
