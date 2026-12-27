import ClockFlow.PatternWorld
import Mathlib.Order.WellFounded

/-! Turn a finite ordering into a chain of masked settings. Its
initial segments form a family closed under intersections. -/
noncomputable section
namespace ClockFlow.Schedule
open Matrix Finset Conserving Tag Order Cube
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J D : Type*} [Fintype J] [DecidableEq J]
  {A B U : Finset J} {i : J} {C : Finset J → Prop}
  {x y : Bits J} {a : ℝ}
variable [Fintype I] [DecidableEq I] {w : Bits J → Bits J → ℝ}
  {E : D → Operator I}
variable {n : ℕ} {π ρ : J ≃ Fin n}

def initial (π : J ≃ Fin n) (k : ℕ) := univ.filter fun i => (π i).val < k

def down (π : J ≃ Fin n) (A : Finset J) :=
  ∀ i ∈ A, ∀ j, π j ≤ π i → j ∈ A

theorem down_family (π : J ≃ Fin n) : Family (down π) := by
  refine ⟨fun i h => (notMem_empty _ h).elim,fun _ _ j _ => mem_univ j,?_⟩
  intro A B x y i h j k
  exact mem_inter.mpr ⟨x i (mem_inter.mp h).1 j k,y i (mem_inter.mp h).2 j k⟩

omit [DecidableEq J] in
theorem mem_initial (π : J ≃ Fin n) (k : ℕ) (i : J) :
    i ∈ initial π k ↔ (π i).val < k := by simp [initial]

def scan (π : J ≃ Fin n) (h : 0<n) : Chain J n where
  atCut := initial π
  pos := h
  start := by ext i; simp [mem_initial]
  stop := by ext i; simp [mem_initial]
  grow k _ := by
    intro i m
    exact (mem_initial _ _ _).mpr (Nat.lt_succ_of_lt ((mem_initial _ _ _).mp m))

theorem scan_width (π : J ≃ Fin n) (h : 0<n) : (scan π h).width 1 := by
  intro k t
  let j : J := π.symm ⟨k,t⟩
  have r : initial π (k+1) \ initial π k ⊆ {j} := by
    intro i m
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    rw [mem_initial] at a b
    rw [mem_singleton]
    apply π.injective
    rw [show j=π.symm ⟨k,t⟩ from rfl,Equiv.apply_symm_apply]
    exact Fin.ext (by dsimp; omega)
  exact (card_le_card r).trans (le_of_eq (card_singleton _))

omit [DecidableEq J] in
theorem scan_valid (π : J ≃ Fin n) (h : 0<n) : (scan π h).valid (down π) := by
  intro k _ i a j b
  exact (mem_initial π k j).mpr (lt_of_le_of_lt (show (π j).val ≤ (π i).val from b)
    ((mem_initial π k i).mp a))

end ClockFlow.Schedule
