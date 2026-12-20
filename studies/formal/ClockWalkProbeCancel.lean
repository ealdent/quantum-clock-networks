import Formal.ClockWalkProbeSignal

/-!
To compare two reduced strings, pair off equal leading letters. In matrix order those are the final steps. If the strings differ, a nonempty reduced product survives.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WalkProbe
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open scoped Matrix ComplexConjugate
variable {x y : ℂ} {a b : ZMod 5} {i j : Fin 4} {l : List (Fin 4)}
variable {E : Type} {M : E → Mat Bit} {u v : List E} {n : ℕ}

structure Probe (M : E → Mat Bit) (n : ℕ) : Prop where
  unitary : ∀ i, BasisChange (M i)
  involutive : ∀ i, M i * M i = 1
  test : Detects M n

theorem four : Probe gate 1 := ⟨valid,self,signal⟩

theorem reverse (h : Reduced u) : Reduced u.reverse := by
  apply List.isChain_reverse.mpr
  exact List.IsChain.imp (fun _ _ j => Ne.symm j) h

theorem split (i j : E) (a : Reduced (i::u)) (b : Reduced (j::v)) (d : i ≠ j) :
    Reduced ((i::u).reverse ++ j::v) := by
  refine List.isChain_append.mpr ⟨reverse a,b,?_⟩
  simpa using d

theorem tail {i : E} (a : Reduced (i::u)) : Reduced u := by
  cases u with
  | nil => exact .nil
  | cons j v => exact (List.isChain_cons_cons.mp a).2

theorem cancel (p : Probe M n) (i : E) (z : Qubit) :
    M i *ᵥ M i *ᵥ z = z := by
  rw [Matrix.mulVec_mulVec,p.involutive,Matrix.one_mulVec]

theorem undo (p : Probe M n) (u : List E) (x y : Qubit) :
    dot (act M u x) y = dot x (act M u.reverse y) := by
  induction u generalizing y with
  | nil => rfl
  | cons i u ih =>
    rw [act,List.reverse_cons,append,act,act,← ih,
      ← RayFrame.preserve (p.unitary i) (act M u x) (M i *ᵥ y),cancel p]

theorem splice (p : Probe M n) (a : Reduced u) (b : Reduced v) (d : u ≠ v) :
    ∃ l, Reduced l ∧ l ≠ [] ∧ l.length ≤ u.length+v.length ∧ (∀ i ∈ l, i ∈ u ∨ i ∈ v) ∧
      ∀ z, act M u.reverse (act M v z) = act M l z := by
  induction u generalizing v with
  | nil => exact ⟨v,b,Ne.symm d,by simp,fun _ h => Or.inr h,fun _ => rfl⟩
  | cons i u ih =>
    cases v with
    | nil => exact ⟨(i::u).reverse,reverse a,by simp,by simp,fun _ e => Or.inl (List.mem_reverse.mp e),fun _ => rfl⟩
    | cons j v =>
      by_cases r : i=j
      · subst j
        obtain ⟨l,h,g,w,m,t⟩ := ih (tail a) (tail b) (fun e => d (by rw [e]))
        refine ⟨l,h,g,by simp;omega,fun k x => ?_,fun z => ?_⟩
        · exact (m k x).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
        rw [List.reverse_cons,append,act,act,act,cancel p,t]
      refine ⟨_,split i j a b r,by simp,by simp;omega,?_,fun z => (append _ _ _ z).symm⟩
      simp only [List.mem_append,List.mem_reverse]
      exact fun _ e => e

theorem difference (p : Probe M n) (a : Reduced u) (b : Reduced v) (d : u ≠ v) :
    ∃ l, Reduced l ∧ l ≠ [] ∧ l.length ≤ u.length+v.length ∧
      dot (act M u home) (act M v home) = dot home (act M l home) := by
  obtain ⟨l,h,g,t,_,w⟩ := splice p a b d
  exact ⟨l,h,g,t,by rw [undo p,w]⟩

end ClockNetwork.WalkProbe
