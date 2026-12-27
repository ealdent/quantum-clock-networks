import Formal.ClockOddBendTiming

/-!
One radius for a given source works for every finite list of real dates, regardless of the number of labels, and even when the relative spacings depend on the total span.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddBend
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open scoped ComplexConjugate Matrix
open Filter Topology
open UnitaryClock (Model)
open OddLag (First center)
variable {X : Type} [Fintype X] {U : Mat X} {C : Model U} {x : X → ℂ}
variable {p q f g : X → ℝ} {n k j m : ℕ} {s t a b c u v : ℝ}
variable {A B : ℝ × ℝ → ℂ} {R L : ℝ → ℝ} {z : ℂ}

theorem radius (e : dot x x = 1) (a : ¬ OddLag.Balanced C x) :
    ∃ δ > (0:ℝ), ∀ s, 0 < s → s ≤ δ → ∀ u, 0 < u → u < s →
      1/2 < value C x s u ∧ (u ≠ s/2 → value C x s u < value C x s (s/2)) := by
  obtain ⟨δ,h,w⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (uniform e a)
  exact ⟨δ,h,fun s b z => w (show s ∈ Set.Ioc 0 δ from ⟨b,z⟩)⟩

variable {I : Type} [Fintype I] {d : I → ℝ}

theorem detect (e : dot x x = 1) (i j k : I)
    (r : 1/2 < value C x (d k-d i) (d j-d i)) :
    ShellSign.Detectable C x d (-d) := by
  let l : Fin 3 → I := ![i,j,k]
  apply OddPower.select e l
  apply (OddPower.origin C e _ (d i)).mp
  have q : (fun z => (d ∘ l) z - d i) = ![0,d j-d i,d k-d i] := by
    funext z
    fin_cases z <;> simp [l]
  rw [q]
  obtain ⟨M,_,f,w⟩ := (actual C e (d k-d i) (d j-d i)).1
  exact ⟨M,f,fun t W b => by rw [w t W b.1];exact r⟩

theorem all_lists (C : Model U) (e : dot x x = 1) :
    ∃ δ > (0:ℝ), ∀ (I : Type) (_ : Fintype I) (d : I → ℝ), (∀ i j, d j-d i ≤ δ) →
      (ShellSign.Detectable C x d (-d) ↔ ¬ OddLag.Balanced C x ∧ OddPower.Ordered d) := by
  by_cases a : OddLag.Balanced C x
  · exact ⟨1,zero_lt_one,fun I _ d _ => ⟨fun w => (OddLag.silent a e d w).elim,
      fun w => (w.1 a).elim⟩⟩
  obtain ⟨δ,p,h⟩ := radius e a
  refine ⟨δ,p,fun I _ d b => ⟨fun w => ⟨a,OddPower.required e w⟩,?_⟩⟩
  rintro ⟨_,i,j,k,u,v⟩
  exact detect e i j k (h _ (sub_pos.mpr (u.trans v)) (b i k) _ (sub_pos.mpr u)
    (sub_lt_sub_right v _)).1

end ClockNetwork.OddBend
