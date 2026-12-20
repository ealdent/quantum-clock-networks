import Formal.ClockRepeatDateOverlap

/-!
The exact two-copy, one-copy, one-copy score depends only on the original three rays. It is unchanged by embeddings and permutations of the input ports.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open PortAverage (input)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y] {U : Mat X} {x : X → ℂ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)}
variable {f g : ℕ → X → ℂ} {d t n i j k l s : ℕ}
open SignWindow (Orbit)
open LastWindow (Witness Delayed)
open FourDates (Covers center radius)
open DateLimit (Achieves Ceiling)
open UnitaryClock (Model total)
open ShellSign (Allowed outcome dates)
local instance (priority := 2000) (m : ℕ) : DecidableEq (Fin m) :=
  fun i j => Classical.propDecidable (i=j)
variable {r : Fin 4 → ℕ} {m : ℕ} {C : Model U}

theorem value_copies (k : Mirror F G) (u : Normal F) (v : Normal G) (h : F (σ 0)=F (σ 1)) :
    FourDates.Value F G (price (oriented (F ∘ σ)).im) := by
  intro Y _ E e
  have a : ShellSign.record E F (σ 0) = ShellSign.record E F (σ 1) := by
    unfold ShellSign.record
    rw [h]
  have b := relabel (FourDates.mirrored e k) (ShellSign.normal e u) (ShellSign.normal e v) a
  simp only [oriented,Function.comp_apply,ShellSign.record,ShellSign.inner e] at b
  exact b

theorem choose (h : ¬ Function.Injective r) : ∃ σ : Perm, r (σ 0)=r (σ 1) := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,c,e⟩ := h
  let a := Equiv.swap 0 i
  have u : a 0=i := Equiv.swap_apply_left _ _
  have v : a 0 ≠ a 1 := a.injective.ne (by omega)
  have w : a 0 ≠ j := by rwa [u]
  refine ⟨Equiv.swap (a 1) j * a,?_⟩
  exact (congrArg r ((Equiv.swap_apply_of_ne_of_ne v w).trans u)).trans
    (c.trans (congrArg r (Equiv.swap_apply_left (a 1) j)).symm)

theorem covers (a : r (σ 0)=r (σ 1)) :
    LastSignal.Covers s t (r (σ 0)) (r (σ 2)) (r (σ 3)) ↔ Covers r s t := by
  have b (j : ℕ) : j ∈ Set.range r ↔ r (σ 0)=j ∨ r (σ 2)=j ∨ r (σ 3)=j := by
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨k,rfl⟩ := σ.surjective i
      fin_cases k
      exacts [Or.inl rfl,Or.inl a,Or.inr (Or.inl rfl),Or.inr (Or.inr rfl)]
    rintro (e|e|e) <;> exact ⟨_,e⟩
  simp only [FourDates.Covers,b,LastSignal.Covers]

theorem raw (u : Orbit f) (v : Orbit g) (k : Mirror f g)
    (a : r (σ 0)=r (σ 1)) :
    FourDates.Value (f ∘ r) (g ∘ r)
      (1/2 + Real.sqrt 2 * LastSignal.signal f (r (σ 0)) (r (σ 2)) (r (σ 3))/2) :=
  value_copies (σ:=σ) (F:=f ∘ r) (G:=g ∘ r) (fun _ _ => k _ _)
    (fun _ => u.normal _) (fun _ => v.normal _) (congrArg f a)

end ClockNetwork.RepeatDate
