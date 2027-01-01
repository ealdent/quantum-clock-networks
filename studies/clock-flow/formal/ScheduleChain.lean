import ClockFlow.ScheduleClosure

/-! A chain of subsets describes which positions the candidate
mechanism has received. It can reveal several at a time. -/
noncomputable section
namespace ClockFlow.Schedule
open Matrix Finset Conserving Tag Order
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J S L I D R : Type*} [DecidableEq J] [Fintype J] [Fintype L] [DecidableEq L]
  [Fintype I] [DecidableEq I] [AddCommMonoid R]
  {A B : Finset J} {C : Finset J → Prop} {n : ℕ}
  {E : D → Operator I} {K : (J → S) → (J → L) → Operator I}
  {w : (J → S) → (J → L) → R} {s : S} {p : L}

structure Chain (J : Type*) [Fintype J] (n : ℕ) where
  atCut : ℕ → Finset J
  pos : 0<n
  start : atCut 0=∅
  stop : atCut n=univ
  grow : ∀ k<n, atCut k ⊆ atCut (k+1)

def Chain.plan (d : Chain J n) (s : S) (p : L) :
    Plan (J → S) (J → L) n (fun _ => p) where
  input k := hide s (d.atCut k)
  record k := hide p (d.atCut k)
  pos := d.pos
  init := by rw [d.start,hide_empty]
  stop := by rw [d.stop,hide_all]
  known := by rw [d.stop,hide_all]
  stepIn k h := hide_sub s (d.grow k h)
  stepOut k h := hide_sub p (d.grow k h)
  stable _ _ := hide_sub s (Finset.Subset.refl _)

def Chain.valid (d : Chain J n) (C : Finset J → Prop) :=
  ∀ k≤n, C (d.atCut k)

def Chain.width (d : Chain J n) (m : ℕ) :=
  ∀ k<n, (d.atCut (k+1) \ d.atCut k).card ≤ m

theorem chain_test (d : Chain J n) (s : S) (p : L)
    (k : completeAt K) (h : ∀ i, (E i).IsHermitian) (g : neutralAt E K) :
    feasible (d.plan s p) E K ↔ d.valid (autonomous s p (effects K)) := by
  rw [exact_test _ k h g]
  rfl

end ClockFlow.Schedule
