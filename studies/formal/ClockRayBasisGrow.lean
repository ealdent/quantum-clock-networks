import Formal.ClockRayBasisSpan

/-!
A maximal selection of independent rays linked by overlaps contains every nonorthogonal new ray in its span. The remaining rays are orthogonal to the whole selection.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayBasis
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X]
variable {U V : Mat X} {x y : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {s t r : Finset Y} {i j : Y}

theorem cost (p : s.card ≤ rank f s) (q : f j ∉ space f s) :
    (insert j s).card ≤ rank f (insert j s) := by
  have n : j ∉ s := fun e => q (member f e)
  have e : space f s < space f (insert j s) := by
    refine lt_of_le_not_ge (mono f (subset_insert j s)) ?_
    intro w
    exact q (w (member f (mem_insert_self j s)))
  rw [card_insert_of_notMem n]
  exact (Nat.succ_le_of_lt (lt_of_le_of_lt p (Submodule.finrank_lt_finrank_of_lt e)))

theorem start (h : Normal f) (i : Y) : ({i} : Finset Y).card ≤ rank f {i} := by
  have t : f i ≠ 0 := by
    intro e
    have p := h i
    simp [e,dot] at p
  exact cost (s:=∅) (j:=i) (f:=f) (by simp) (by simpa [space] using t)

structure Part (f : Y → X → ℂ) (s t : Finset Y) : Prop where
  inside : s ⊆ t
  active : s.Nonempty
  size : s.card ≤ rank f s
  linked : Together f s
  outside : ∀ i ∈ s, ∀ j ∈ t, f j ∉ space f s → dot (f i) (f j) = 0

theorem grow (h : Normal f) (e : t.Nonempty) : ∃ s, Part f s t := by
  let p (s : Finset Y) := s.Nonempty ∧ s.card ≤ rank f s ∧ Together f s
  let candidates := t.powerset.filter p
  have k : candidates.Nonempty := by
    obtain ⟨i,l⟩ := e
    exact ⟨{i},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr l),
      singleton_nonempty i,start h i,one h i⟩⟩
  obtain ⟨s,r,w⟩ := exists_max_image candidates card k
  obtain ⟨m,a,b,u⟩ := mem_filter.mp r
  have v := mem_powerset.mp m
  refine ⟨s,v,a,b,u,?_⟩
  intro i l j y x
  by_contra q
  have z := w (insert j s) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset y v),
    insert_nonempty ..,cost b x,attach h u l q⟩)
  rw [card_insert_of_notMem (fun t => x (member f t))] at z
  omega

end ClockNetwork.RayBasis
