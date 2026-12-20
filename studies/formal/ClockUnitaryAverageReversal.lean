import Formal.ClockUnitaryAveragePermutation

/-!
An invariant two-copy matrix cannot distinguish positions. Fourth roots first isolate the unordered pair, then one swap of basis labels exchanges the ports.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryAverage
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open CycleProbe (changeBasis)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.Frobenius
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {G : Set (Mat Z)}
open scoped Kronecker
variable {Y : Type} [Fintype Y]

variable {R : Mat (Z × Z)} {x y : Z × Z}

theorem support (h : Fixed (pairs Z) R) (p : R x y ≠ 0) :
    x = y ∨ y = x.swap := by
  by_contra! e
  obtain ⟨i,g⟩ := ExchangeRead.distinguish e.1 e.2
  have m : Matrix.diagonal (ExchangeRead.color i) ∈ pairs Z := by
    refine ⟨_,phase i,?_⟩
    rw [Matrix.diagonal_kronecker_diagonal];rfl
  exact g (diagonal (h _ m) p).symm

theorem symmetric (h : Fixed (pairs Z) R) (x y : Z × Z) :
    R x.swap y.swap = R x y := by
  by_cases p : x = y ∨ y = x.swap
  · let f := Equiv.swap x.1 x.2
    have j : relabel (Prod.map f f) ∈ pairs Z :=
      ⟨_,permutation f.injective,together ..⟩
    have b := equivariant (f.injective.prodMap f.injective) (h _ j) x y
    have l : Prod.map f f x = x.swap := by simp [Prod.map,f];rfl
    have r : Prod.map f f y = y.swap := by
      rcases p with e|e
      · rwa [← e]
      rw [e];simp [Prod.map,f]
    rwa [l,r] at b
  have e : R x y = 0 := Classical.byContradiction fun t => p (support h t)
  rw [e]
  by_contra t
  apply p
  have g := support h t
  simpa only [Prod.swap_inj,Prod.swap_swap,Prod.swap_eq_iff_eq_swap] using g

theorem agree (h : Fixed (pairs Z) R) (A B : Mat Z) :
    (R * (A ⊗ₖ B)).trace = (R * (B ⊗ₖ A)).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.kroneckerMap_apply]
  apply Fintype.sum_equiv (Equiv.prodComm Z Z)
  intro x
  apply Fintype.sum_equiv (Equiv.prodComm Z Z)
  intro y
  simp only [Equiv.prodComm_apply,symmetric h,Prod.fst_swap,Prod.snd_swap]
  rw [mul_comm (B _ _)]

theorem erased (A B : Mat Z) : 0 ∈ mixes (pairs Z) (A ⊗ₖ B - B ⊗ₖ A) := by
  apply identify (pair_group Z) (fun _ _ => Commute.zero_right _)
  intro R h
  rw [mul_zero,Matrix.trace_zero,mul_sub,Matrix.trace_sub,agree h A B,sub_self]

end ClockNetwork.UnitaryAverage
