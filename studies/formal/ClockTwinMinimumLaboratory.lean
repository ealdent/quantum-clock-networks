import Formal.ClockTwinMinimumGroup

/-!
Realize each translated logical orbit as a family of allowed physical inputs at an arbitrary prescribed origin. One physical frame works for every requested date list.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TwinMinimum
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open UnitaryClock (Model)
open ShellSign (Allowed)
open scoped Matrix ComplexOrder MatrixOrder Kronecker ComplexConjugate Matrix.Norms.Frobenius
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {U : Mat X} {V : Mat Y} {C : Model U} {B : Model V}
variable {x : X → ℂ} {y : Y → ℂ}
variable {d : I → ℝ} {l : J → ℝ} {t s a b : ℝ}

def lift (C : Model U) (t : ℝ) (u : Frame X) :=
  FrameShell.extension (UnitaryClock.embed C) (inverse u) *
    UnitaryClock.phases (UnitaryClock.localLaw C) (-t)

theorem allowed (C : Model U) (t : ℝ) (u : Frame X) :
    Allowed (UnitaryClock.total C) (lift C t u) ∧ lift C t u *
      UnitaryClock.phases (UnitaryClock.localLaw C) t =
      FrameShell.extension (UnitaryClock.embed C) (inverse u) :=
  ShellSign.remove ⟨FrameShell.extended (UnitaryClock.encoded C) (valid u),
    FrameShell.law (UnitaryClock.shell C) _⟩ _ t

def view (C : Model U) (x : X → ℂ) (d : I → ℝ) (u : Frame X) (i : I) :=
  FrameShell.send (UnitaryClock.embed C) (shown (ShellSign.list C x d) u i)

omit [Fintype I] in
theorem visible (C : Model U) (x : X → ℂ) (d : I → ℝ) (t : ℝ) (u : Frame X) :
    ShellSign.inputs C x d t (lift C t u) = view C x d u := by
  rw [ShellSign.underlying,(allowed C t u).2]
  funext i
  rw [RayFrame.view,ShellSign.record,← ShellSign.projector,
    FrameShell.on_image (UnitaryClock.encoded C)]
  rfl

omit [Fintype I] in
theorem smooth (C : Model U) (x : X → ℂ) (d : I → ℝ) : Continuous (view C x d) := by
  refine continuous_pi fun i => ?_
  have v := (continuous_apply i).comp (displayed (ShellSign.list C x d))
  let E := UnitaryClock.embed C
  exact ((continuous_const (y:=E)).matrix_mul v).matrix_mul (continuous_const (y:=Eᴴ))

theorem erase (C : Model U) (e : dot x x = 1) (n : ¬ ShellSign.Detectable C x d (-d)) :
    ∃ w : Frame X, ∀ u : Frame X, view C x d (w*u) = view C x (-d) u := by
  rw [ShellSign.detectable C e,RayFrame.criterion (ShellSign.prepared C e _)
    (ShellSign.prepared C e _),not_not] at n
  obtain ⟨w,v⟩ := translate n
  exact ⟨w,fun u => by funext i;rw [view,v,view]⟩

theorem three (h : OddPower.Ordered d) : 3 ≤ Fintype.card I := by
  obtain ⟨i,j,k,v,w⟩ := h
  let f : Fin 3 → I := ![i,j,k]
  have g : Function.Injective f := by
    have u := ne_of_apply_ne d v.ne
    have z := ne_of_apply_ne d w.ne
    have k := ne_of_apply_ne d (v.trans w).ne
    intro a b
    fin_cases a <;> fin_cases b <;> simp [f,u,u.symm,z,z.symm,k,k.symm]
  simpa using Fintype.card_le_of_injective f g

end ClockNetwork.TwinMinimum
