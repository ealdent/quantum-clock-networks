import Formal.ClockOddMeterTiming

/-!
One choice of outcome labels suffices throughout the short interval. The same exact score is attainable under either sign separately, with arbitrary origins and frames under the two signs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddMeter
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (Three copies changeBasis)
open UnitaryAverage (BasisChange)
open ShellSign (Allowed record)
open FrameShell (Iso)
open BinarySign (mat)
open scoped ComplexConjugate Matrix
open Filter Topology
local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {W : Mat Y} {E : Matrix Y X ℂ}
variable {f g : Fin 3 → X → ℂ} {d l : Fin 3 → ℝ}
variable {u v a b t s : ℝ} {m k : ℕ}
variable {M : Operator (Fin 3 → X)} {T : Operator (Three X)}
open UnitaryClock (Model embed)
variable {C : Model U} {x : X → ℂ}
open OddPower (three dates triangle scale)
open OddLag (First center)
open CycleProbe (omega)
open OddScore (link edge)
variable {Z : Type} [Fintype Z] {P Q : Operator Z} {ρ : Mat Z} {z : ℂ}

theorem bit (X : Type) [Fintype X] (a b : ℝ) (h : 0 < a ↔ 0 < b) :
    device X a = device X b := by
  simp only [device,h]

theorem worst (C : Model U) (e : dot x x = 1) (s u t : ℝ) (M : Operator (Fin 3 → X × X))
    (h : Effect M) :
    ∃ W, Allowed (UnitaryClock.total C) W ∧
      (rate C x ![0,u,s] M t W ≤ OddBend.value C x s u ∨
        1 - rate C x (- ![0,u,s]) M t W ≤ OddBend.value C x s u) := by
  obtain ⟨W,w,q⟩ := (OddBend.actual C e s u).2 _ h t
  refine ⟨W,w,?_⟩
  change (rate C x ![0,u,s] M t W + 1 - rate C x (- ![0,u,s]) M t W)/2 ≤ _ at q
  by_contra! z
  linarith [z.1,z.2]

theorem one_bit (e : dot x x = 1) (a : ¬ OddLag.Balanced C x) :
    ∃ (b : ℝ) (δ : ℝ), (b=1 ∨ b= -1) ∧ 0 < δ ∧ Fits (device (X × X) b) ∧
      ∀ s, 0 < s → s ≤ δ → ∀ u, 0 < u → u < s →
        Equalized C x ![0,u,s] (device (X × X) b) (OddBend.value C x s u) ∧
          1/2 < OddBend.value C x s u := by
  obtain ⟨k,h⟩ := OddLag.first.mp a
  have r := (OddLag.range h (OddLag.centered C.F (OddLag.normalized C e))).1
  obtain _|l := k
  · omega
  obtain ⟨δ,p,j⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (performance e h)
  let b : ℝ := if 0 < calibrated C x l then 1 else -1
  have z : 0 < b ↔ 0 < calibrated C x l := by unfold b;split <;> norm_num <;> linarith
  refine ⟨b,δ,by unfold b;split <;> simp,p,fits _ _,?_⟩
  rw [bit _ _ _ z]
  exact fun s w v => j (show s ∈ Set.Ioc 0 δ from ⟨w,v⟩)

end ClockNetwork.OddMeter
