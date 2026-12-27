import Formal.ClockRayBasisGrow

/-!
Disjoint orthogonal pieces use disjoint parts of the dimension budget. This handles records with zero overlaps and arbitrary repeated labels.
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

theorem zero_span (e : ∀ i ∈ s, dot x (f i) = 0) (h : y ∈ space f s) :
    dot x y = 0 := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,t,rfl⟩ := hy
    exact e i t
  | zero => simp [dot]
  | add y z _ _ a b => rw [dot_add_r,a,b,zero_add]
  | smul a y _ p => rw [dot_scale_r,p,mul_zero]

def rest (f : Y → X → ℂ) (s t : Finset Y) := t.filter (fun j => f j ∉ space f s)

theorem smaller (p : Part f s t) : rest f s t ⊂ t := by
  rw [rest,ssubset_iff_of_subset (filter_subset _ t)]
  obtain ⟨i,b⟩ := p.active
  exact ⟨i,p.inside b,fun h => (mem_filter.mp h).2 (member f b)⟩

theorem disjoint (p : Part f s t) : Disjoint (space f s) (space f (rest f s t)) := by
  rw [Submodule.disjoint_def]
  intro x a b
  have e : dot x x = 0 := by
    apply zero_span _ a
    intro i l
    rw [← dual]
    have k : dot (f i) x = 0 :=
      zero_span (fun j y => p.outside i l j (mem_filter.mp y).1 (mem_filter.mp y).2) b
    rw [k,map_zero]
  rw [dot_self,Complex.ofReal_eq_zero] at e
  exact (weight_zero x).mp e

theorem budget (p : Part f s t) :
    rank f s + rank f (rest f s t) ≤ rank f t := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq (space f s) (space f (rest f s t))
  rw [(disjoint p).eq_bot,finrank_bot,add_zero] at e
  unfold rank
  rw [← e]
  exact Submodule.finrank_mono (sup_le (mono f p.inside) (mono f (smaller p).1))

end ClockNetwork.RayBasis
