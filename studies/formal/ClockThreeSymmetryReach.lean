import Formal.ClockThreeSymmetryCollapse

/-!
With three distinct letters available, one row of an invariant matrix determines all rows. First move a letter by a swap, then move the remaining letters by swaps or substitutions.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ThreeSymmetry
open Readout Resonance Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}

def EmptyRow (R : Mat (Three Z)) (x : Three Z) := ∀ y, R x y = 0

theorem send (h : Invariant R) (e : EmptyRow R x) (f : Equiv.Perm Z) :
    EmptyRow R (map3 f x) := by
  intro y
  obtain ⟨z,rfl⟩ := (Finite.surjective_of_injective
    ((f.injective.prodMap f.injective).prodMap f.injective)) y
  exact (relabeled h f.injective x z).trans (e z)

theorem join (h : Invariant R) (e : EmptyRow R x) (i j : Z) :
    EmptyRow R (map3 (merge i j) x) := by
  by_cases p : i=j
  · subst j
    have g : merge i i = id := by ext y;simp [merge];exact Eq.symm
    rw [g];exact e
  intro y
  rw [← UnitaryAverage.row (map3 (merge i j)) R x y,(collapse p h).eq,Matrix.mul_apply]
  exact sum_eq_zero fun z _ => by rw [e z,zero_mul]

theorem second (h : Invariant R) (e : EmptyRow R ((i,j),k))
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) (t : Z) :
    ∃ u, i ≠ u ∧ t ≠ u ∧ EmptyRow R ((i,t),u) := by
  by_cases w : i=t
  · subst t
    exact ⟨k,b,b,by simpa [map3,Prod.map,merge,a,c.symm] using join h e j i⟩
  let f := Equiv.swap j t
  have g : f i = i := Equiv.swap_apply_of_ne_of_ne a w
  have v : f j = t := Equiv.swap_apply_left _ _
  refine ⟨f k,g ▸ f.injective.ne b,v ▸ f.injective.ne c,?_⟩
  simpa only [map3,Prod.map,g,v] using send h e f

theorem reach (h : Invariant R) (e : EmptyRow R ((i,j),k))
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) : R = 0 := by
  ext ⟨⟨s,t⟩,u⟩ y
  let f := Equiv.swap i s
  have v : f i = s := Equiv.swap_apply_left _ _
  have z : EmptyRow R ((f i,f j),f k) := send h e f
  obtain ⟨w,q,r,g⟩ := second h z (f.injective.ne a) (f.injective.ne b) (f.injective.ne c) t
  have m := join h g w u
  rw [v] at m q
  simpa [map3,Prod.map,merge,q,r] using m y

end ClockNetwork.ThreeSymmetry
