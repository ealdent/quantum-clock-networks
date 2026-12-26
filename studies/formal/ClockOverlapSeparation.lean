import Formal.ClockOverlapSpacing

/-! The threshold for spatially local matrix elements. A comparison
is allowed to involve every register of the banks in its support.
A sum of terms can have no common untouched bank. -/
noncomputable section
namespace ClockNetwork.Overlap.Stack
open Wire Resident RingPair
open Resident.Ring (Mask turn Good bad ahead back)
variable {n m : ℕ}

open Finset MatrixTest
variable [NeZero m] {s t : Line n m}

def Outside (S : Finset (Fin m)) (s t : Line n m) :=
  ∀ k, k ∉ S → s k = t k

theorem distance (h : 2 ≤ n) (l : m ≤ n) (a : Valid s) (b : Valid t)
    (d : s ≠ t) {S : Finset (Fin m)} (u : Outside S s t) : m ≤ S.card + 1 := by
  have e : (Sᶜ : Finset (Fin m)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i p j q
    by_contra ne
    exact d (any_two h l a b ne (u i (mem_compl.mp p)) (u j (mem_compl.mp q)))
  rw [card_compl,Fintype.card_fin] at e
  omega

theorem same_direction (h : 2 ≤ n) (a : Valid s) (b : Valid t)
    (d : s ≠ t) (same : label s = label t) (i : Fin m) : s i ≠ t i :=
  fun e => d (rigid h a b same i e)

theorem sharp (h : 2 ≤ n) (l : 2 ≤ m) (i : Fin m) {x : Word n} (g : Good x.flags) :
    ∃ s t : Line n m, Valid s ∧ Valid t ∧ s ≠ t ∧ s i = x ∧ t i = x ∧
      Outside ({i}ᶜ : Finset (Fin m)) s t := by
  obtain ⟨s,⟨a,p,e⟩,_⟩ := either_side h l i x g true
  obtain ⟨t,⟨b,q,f⟩,_⟩ := either_side h l i x g false
  refine ⟨s,t,a,b,?_,e,f,?_⟩
  · intro eq
    rw [eq,q] at p
    contradiction
  · intro k d
    have u : k = i := by simpa using d
    rw [u,e,f]

/-- This condition on the matrix support is weaker than having the
form of a local operator tensored with identity elsewhere. -/
def OnBanks (S : Finset (Fin m)) (A : Op (Line n m)) :=
  ∀ s t, A s t ≠ 0 → Outside S s t

def Sparse (A : Op (Line n m)) :=
  ∀ s t, Valid s → Valid t → s ≠ t → A s t = 0

theorem off_diagonal (h : 2 ≤ n) (l : m ≤ n)
    {S : Finset (Fin m)} (few : S.card + 2 ≤ m)
    {A : Op (Line n m)} (k : OnBanks S A) : Sparse A := by
  intro s t a b d
  by_contra e
  have := distance h l a b d (k s t e)
  omega

theorem untouched (h : 2 ≤ n) {S : Finset (Fin m)} {k j : Fin m}
    (u : k < j) (v : j.val-k.val < n) (x : k ∉ S) (y : j ∉ S)
    {A : Op (Line n m)} (p : OnBanks S A) : Sparse A := by
  intro s t a b d
  by_contra e
  have r := p s t e
  exact d (nearby h a b j.isLt u v (by simpa using r k x) (by simpa using r j y))

theorem total {I : Type} [Fintype I] (A : I → Op (Line n m)) (p : ∀ i, Sparse (A i)) :
    Sparse (fun x y => ∑ i, A i x y) :=
  fun x y a b d => sum_eq_zero fun i _ => p i x y a b d

end ClockNetwork.Overlap.Stack
