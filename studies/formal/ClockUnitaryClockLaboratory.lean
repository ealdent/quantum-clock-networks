import Formal.ClockUnitaryClockPhysical

/-!
The full source theorem. One encoding and one continuous group work simultaneously for all states and times. The two systems have equal dimension, with no requirement that the matched subspace exhaust the energy shell.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V A B H K D : Mat X} {z : ℂ} {x y : X → ℂ}
variable {n i j : ℕ}
open ToneRead (spin)
variable {F : X → ℝ} {t s : ℝ}
open FrameShell (Iso Shell)
variable {Z : Type} [Fintype Z] {E : Matrix Y X ℂ} {L : Y → ℝ} {r : ℝ}

theorem support (C : Model U) (A : Mat X) (t : ℝ) (p q : X × X)
    (h : source C A t p q ≠ 0) : total C p = 2*Real.pi ∧ total C q = 2*Real.pi := by
  rw [translate] at h
  by_contra e
  apply h
  simp only [FrameShell.send,Matrix.mul_apply,Matrix.conjTranspose_apply,sum_mul]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  by_cases a : embed C p j = 0
  · simp [a]
  have b : embed C q i = 0 := by
    by_contra b
    exact e ⟨shell C _ _ a,shell C _ _ b⟩
  simp [b]

theorem advance (C : Model U) (t : ℝ) (A : Mat X) (n : ℕ) :
    source C A (t+n) = FrameShell.send (embed C) (changeBasis (drive C t * U^n) A) ∧
    source C A (t-n) = FrameShell.send (embed C) (changeBasis (drive C t * Uᴴ^n) A) := by
  have e (x y : ℝ) : drive C (x+y) = drive C x * drive C y := group C.valid _ _ _
  rw [translate,translate,sub_eq_add_neg,e,e,(samples C n).1,(samples C n).2]
  exact ⟨rfl,rfl⟩

theorem laboratory (h : BasisChange U) :
    ∃ C : Model U, Iso (embed C) ∧ Shell (embed C) (total C) (2*Real.pi) ∧
      Continuous (drive C) ∧ drive C 0 = 1 ∧ drive C 1 = U ∧
      (∀ t, BasisChange (drive C t)) ∧ (∀ s t, drive C (s+t) = drive C s * drive C t) ∧
      (∀ A : Mat X, State A → ∀ t, Physical C A t) ∧
      (∀ A : Mat X, ∀ t, source C A t = FrameShell.send (embed C) (changeBasis (drive C t) A)) := by
  obtain ⟨C⟩ := realize h
  exact ⟨C,encoded C,shell C,continuous _ _,origin C,one C,unitary C.valid _,
    group C.valid _,fun _ => physical C,translate C⟩

end ClockNetwork.UnitaryClock
