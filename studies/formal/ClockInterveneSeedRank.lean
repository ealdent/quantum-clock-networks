import Formal.ClockInterveneSeedProduct

/-! Stationarity makes a diagonal minor of the matrix obtained by grouping pairs of clock and meter indices. Each distinct signed clock gap with a surviving entry costs a separate term, even for mixed factors. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
namespace Seed
open Internal Bridge
variable {I J O : Type} {m : ℕ}
variable [Fintype A] [Fintype B] [Fintype I] [Fintype J]

theorem diagonal_bound (a b : J → I → ℂ)
    (z : ∀ j, ∑ i, a j i * b j i ≠ 0)
    (h : ∀ j k, j ≠ k → ∑ i, a j i * b k i = 0) :
    Fintype.card J ≤ Fintype.card I := by
  have f : LinearIndependent ℂ a := by
    by_contra t
    obtain ⟨c,e,j,n⟩ := Fintype.not_linearIndependent_iff.mp t
    have g : ∑ i, (∑ k, c k * a k i) * b j i = 0 := by
      refine sum_eq_zero fun i _ => ?_
      have r := congrFun e i
      simp only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at r
      rw [r,zero_mul]
    simp only [sum_mul,mul_assoc] at g
    rw [sum_comm] at g
    simp only [← mul_sum] at g
    rw [sum_eq_single j] at g
    · exact mul_ne_zero n (z j) g
    · intro k _ l
      rw [h k j l,mul_zero]
    · simp
  simpa [Module.finrank_pi] using f.fintype_card_le_finrank

def jump (H : A → ℝ) (x y : A × B) := H x.1 - H y.1

theorem bound {H : A → ℝ} {F : B → ℝ} {S : Table (A × B)} {k : ℕ}
    (h : Invariant (sumLaw H F) S) (c : costAtMost S k)
    (x y : J → A × B) (a : Function.Injective (fun j => jump H (x j) (y j)))
    (u : ∀ j, S (x j) (y j) ≠ 0) : Fintype.card J ≤ k := by
  obtain ⟨I,i,p,ρ,τ,b,_,_,_,v⟩ := c
  apply le_trans _ b
  apply diagonal_bound (fun j i => (p i:ℂ) * ρ i (x j).1 (y j).1)
    (fun j i => τ i (x j).2 (y j).2)
  · intro j
    simpa only [mul_assoc,v (x j) (y j)] using u j
  intro j l ne
  have s : sumLaw H F (x l) = sumLaw H F (y l) :=
    by_contra fun e => u l (h _ _ e)
  have d : sumLaw H F ((x j).1,(x l).2) ≠ sumLaw H F ((y j).1,(y l).2) := by
    intro g
    apply ne
    apply a
    simp only [sumLaw,jump] at g s ⊢
    linarith
  simpa only [v,mul_assoc] using h _ _ d

theorem missing {H : A → ℝ} {F : B → ℝ} {S : Table (A × B)} {k : ℕ}
    (h : Invariant (sumLaw H F) S) (c : costAtMost S k)
    (x y : J → A × B) (a : Function.Injective (fun j => jump H (x j) (y j)))
    (e : k < Fintype.card J) : ∃ j, S (x j) (y j) = 0 := by
  by_contra! b
  exact e.not_ge (bound h c x y a b)

omit [Fintype I] [Fintype J] in
theorem populated {S : Table A} (h : State S) : ∃ x, S x x ≠ 0 := by
  by_contra! z
  have p := h.one
  simp [Sector.total,z] at p

theorem plus_diagonal {H : A → ℝ} {F : B → ℝ} {S : Table (A × B)} {k : ℕ}
    (s : State S) (h : Invariant (sumLaw H F) S) (c : costAtMost S k)
    (x y : J → A × B) (a : Function.Injective (fun j => jump H (x j) (y j)))
    (n : ∀ j, jump H (x j) (y j) ≠ 0) (e : k < Fintype.card J + 1) :
    ∃ j, S (x j) (y j) = 0 := by
  obtain ⟨p,g⟩ := populated s
  let X : Option J → A × B := fun i => i.elim p x
  let Y : Option J → A × B := fun i => i.elim p y
  have w : Function.Injective (fun j => jump H (X j) (Y j)) := by
    rintro (_|i) (_|j) l
    · rfl
    · exact (n j (l.symm.trans (sub_self _))).elim
    · exact (n i (l.trans (sub_self _))).elim
    · exact congrArg some (a l)
  obtain ⟨(_|j),b⟩ := missing h c X Y w (by simpa using e)
  · exact (g b).elim
  exact ⟨j,b⟩

end Seed
end Decision

end ClockNetwork.Intervene.Visibility
