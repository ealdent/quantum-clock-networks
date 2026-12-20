import Formal.ClockOddPowerTwo

/-!
The minimum number of distinct real dates is three whenever the distribution is asymmetric. On any finite list, contraction of all delays works exactly under this condition and the presence of three distinct offsets.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}
open Filter Topology
open UnitaryClock (Model drive)
variable {U : Mat X} {C : Model U} {x : X → ℂ} {d : I → ℝ}
open OddLag (center mean moment wave First Centered Balanced)
open Asymptotics
variable {A B : ℝ → ℂ} {b : ℝ}

theorem origin (C : Model U) (e : dot x x = 1) (d : I → ℝ) (a : ℝ) :
    ShellSign.Detectable C x (fun i => d i-a) (-(fun i => d i-a)) ↔
    ShellSign.Detectable C x d (-d) := by
  rw [ShellSign.products C e,ShellSign.products C e]
  simp only [loopValue,OddLag.dates,Pi.neg_apply,neg_sub_neg,sub_sub_sub_cancel_right]

theorem select {J : Type} [Fintype J] (e : dot x x = 1) (r : J → I)
    (h : ShellSign.Detectable C x (d ∘ r) (-(d ∘ r))) :
    ShellSign.Detectable C x d (-d) := by
  rw [ShellSign.detectable C e] at h ⊢
  apply (criterion (ShellSign.prepared C e _) (ShellSign.prepared C e _)).mpr
  rintro ⟨W,w,v⟩
  exact RayFrame.excludes (f:=ShellSign.list C x (d ∘ r)) (g:=ShellSign.list C x (-(d ∘ r)))
    ⟨W,w,fun j => v (r j)⟩ h

theorem any_list (e : dot x x = 1) (a : ¬ Balanced C x) (h : Ordered d) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ShellSign.Detectable C x (dates d t) (-(dates d t)) := by
  obtain ⟨i,j,l,r,s⟩ := h
  let y : Fin 3 → I := ![i,j,l]
  filter_upwards [sufficiently_small e a (sub_pos.mpr r) (sub_pos.mpr s)] with t w
  apply select e y
  apply (origin C e _ (d i*t)).mp
  have m : (fun z => (dates d t ∘ y) z - d i*t) = dates (three (d j-d i) (d l-d j)) t := by
    funext z
    fin_cases z <;> simp [dates,y,three] <;> ring
  rw [m]
  exact w

theorem fixed (C : Model U) (e : dot x x = 1) (d : I → ℝ) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ShellSign.Detectable C x (dates d t) (-(dates d t))) ↔
      ¬ Balanced C x ∧ Ordered d := by
  constructor
  · intro h
    obtain ⟨t,r,b⟩ := (h.and self_mem_nhdsWithin).exists
    refine ⟨fun w => OddLag.silent w e _ r,?_⟩
    obtain ⟨i,j,l,u,v⟩ := required e r
    have z : 0 < t := b
    exact ⟨i,j,l,(mul_lt_mul_iff_left₀ z).mp u,(mul_lt_mul_iff_left₀ z).mp v⟩
  exact fun w => any_list e w.1 w.2

end ClockNetwork.OddPower
