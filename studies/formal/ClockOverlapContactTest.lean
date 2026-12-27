import Formal.ClockOverlapPadWorld

/-! A present test may see the entire two-bank word, including hidden
data. Compare its answer with the possible local neighbours of this
word. Neither dynamics nor a ground-state restriction enters. -/
noncomputable section
namespace ClockNetwork.Overlap.Pad
open Resident Wire
open Pair (Row LearnedBoth)
open RingPair (spread touch both)
open Resident.Ring (Mask turn)
variable {n : ℕ} [NeZero n]

def exampleWord (x : Word n) (m : ℕ) :=
  spread {x with left := Book.blank true} m

theorem allowed (h : 2 ≤ n) (x : Word n) (m : ℕ) (u : m + 1 < n) :
    Local (exampleWord x m) :=
  checked.mpr ⟨RingPair.spread_ok h _ m u,true,rfl,stripe_fits true _,stripe_fits true _⟩

theorem three (x : Word n) (m : ℕ) (u : m+3 < n) :
    let r := exampleWord x (m+1)
    let l := exampleWord x m
    let k := exampleWord x (m+2)
    let i : Fin n := ⟨m+1,by omega⟩
    Local r ∧ Local l ∧ Local k ∧ touch r l ∧ touch r k ∧
    Gain r.2.flags r.1.flags r.1.data i ∧
    LearnedBoth l r r.1.data i ∧ ¬LearnedBoth k r r.1.data i ∧ ¬LearnedBoth r r r.1.data i := by
  have h : 2 ≤ n := by omega
  let y : Word n := {x with left := Book.blank true}
  obtain ⟨t,a,b⟩ := RingPair.tables y m (by omega)
  obtain ⟨f,g,j⟩ := RingPair.novel y m (by omega)
  dsimp only
  rw [a] at f
  rw [b] at g
  have v := allowed h x (m+1) (by omega)
  refine ⟨v,allowed h x m (by omega),allowed h x (m+2) u,
    ((RingPair.exactly h t).mpr (Or.inr a.symm)).2,
    ((RingPair.exactly h t).mpr (Or.inl b.symm)).2,?_,f,g,j⟩
  rw [interior h v (by simp) (by simp; omega)]
  simp [exampleWord,spread,RingPair.page,Ring.stripe]

/-- Even a test on the full present configuration cannot agree
with the gain verdict for every local candidate predecessor. -/
theorem no_decision (x : Word n) (m : ℕ) (u : m+3 < n) :
    let r := exampleWord x (m+1)
    let i : Fin n := ⟨m+1,by omega⟩
    ¬∃ test : Row n → Prop, ∀ s, Local s → touch r s →
      (test r ↔ LearnedBoth s r r.1.data i) := by
  obtain ⟨_,l,k,a,b,_,g,d,_⟩ := three x m u
  dsimp only
  rintro ⟨test,h⟩
  exact d ((h _ k b).mp ((h _ l a).mpr g))

/-- The common pad cannot differ if even one of its entries agrees. -/
theorem stable {r s : Row n} (t : Local r) (z : Local s) {i : Fin n}
    (e : r.1.left i = s.1.left i) : r.1.left = s.1.left := by
  obtain ⟨_,b,p,_⟩ := checked.mp t
  obtain ⟨_,c,q,_⟩ := checked.mp z
  rw [p,q] at e ⊢
  exact congrArg Book.blank (show b = c from e)

end ClockNetwork.Overlap.Pad
