import ClockFlow.BasisMarginals
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Matching both marginals, conservation and independent label symmetries
still permits every disagreement in the interval, in a single stationary state. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {x : I → ℂ} {i j : I} {e : L → I → ℂ}
open GroundRelation Finset
open scoped ComplexOrder
variable {p : I → ℝ}

open scoped Kronecker

theorem pair_fixed [Nonempty I] (d : distinguishes D)
    (u : U ∈ unitary (Operator I)) (c : selectable D (channel U))
    (a : allowed D A) (b : allowed D B) (p : I → ℝ) :
    Commute (A ⊗ₖ B) (pairState p U) := by
  have k := (matrix_criterion u).mp c B b
  have v := diagonal_form d (allowed_iff.mp b).2
  have w := diagonal_form d (allowed_iff.mp a).2
  rw [v] at k
  rw [w,v,diagonal_kronecker_diagonal]
  apply diagonal_test.mpr
  rintro ⟨l,i⟩ ⟨m,j⟩ n
  have t : l=m := by by_contra g; simp [pair_entry,g] at n
  subst m
  have s := diagonal_test.mp k
  have r : U i l≠0 := by intro h; simp [pair_entry,h] at n
  have q : U j l≠0 := by intro h; simp [pair_entry,h] at n
  exact congrArg (A l l*·) ((s _ _ r).trans (s _ _ q).symm)

theorem coexist [Nonempty I] (d : distinguishes D)
    (w : ∀ j, 0≤p j) (s : ∑ j, p j=1) {y : ℝ}
    (r : y ∈ Set.Icc 0 (mobileMass D (keep e (occupations p)) p)) :
    ∃ W : Operator (I × I), density W ∧
      (∀ l (x : I → ℂ), Commute (diagonal (fun z : I × I => x z.1+e l z.2)) W) ∧
      (∀ A B, allowed D A → allowed D B → Commute (A ⊗ₖ B) W) ∧
      (∀ i j, ∑ a, W (i,a) (j,a)=diagonal (occupations p) i j) ∧
      (∀ i j, ∑ a, W (a,i) (a,j)=diagonal (occupations p) i j) ∧
      1-∑ j, (W (j,j) (j,j)).re=y := by
  obtain ⟨U,a,b,k,v⟩ := (same_range d w _).mpr r
  exact ⟨_,pair_density w s a.1,fun l x => pair_stationary a p x l,
    fun _ _ g h => pair_fixed d a.1 b g h _,pair_left a.1 p,
    fun i j => (pair_right U p i j).trans (congrArg (fun M => M i j) k),
    (pair_disagreement U s).trans v⟩

end ClockFlow.Conserving
