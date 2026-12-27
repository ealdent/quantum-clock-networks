import Formal.ClockDateLimitStationary

/-!
No pair of mirror inputs can convey a sign under a hidden basis. At three ports the central triangle attains the exact optimum, with arbitrary labels and any origin.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateLimit
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open FrameShell (Iso Shell pull)
open ShellSign (Allowed record dates outcome)
open UnitaryClock (Model total)
open SignWindow (Orbit)
open LastWindow (Witness Delayed)
open FourDates (center prediction Inside Covers)
open scoped ComplexConjugate Matrix
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {U V : Mat X} {x : X → ℂ} {E : Matrix Y X ℂ}
variable {F G : I → X → ℂ} {f g : ℕ → X → ℂ} {H L : Y → ℝ}
variable {n m d t i j k s : ℕ} {v o : ℝ}
local instance (priority := 2000) (m : ℕ) : DecidableEq (Fin m) :=
  fun i j => Classical.propDecidable (i=j)
variable {r : Fin m → ℕ} {C : Model U}

theorem involution (p : Equiv.Perm (Fin m)) (h : m ≤ 2) : p*p=1 := by
  apply Equiv.ext
  intro i
  change p (p i) = i
  by_cases e : p i=i
  · rw [e,e]
  have b : p (p i) ≠ p i := p.injective.ne e
  omega

theorem few (u : BasisChange U) (e : dot x x=1) (C : Model U) (r : Fin m → ℕ)
    (h : m ≤ 2) : Ceiling C x r (1/2) := by
  let f := SignWindow.run U x ∘ r
  let g := SignWindow.run Uᴴ x ∘ r
  have a : Normal f := fun i => (SignWindow.clock u e).normal _
  have b : Normal g := fun i => (SignWindow.opposite u e).normal _
  have k : Mirror f g := fun i j => SignWindow.mirror u e _ _
  have l : RayFrame.Same f g := by
    by_contra w
    obtain ⟨p,y⟩ := (RayFrame.sign a b k).mp ((RayFrame.criterion a b).mpr w)
    exact y (SparseCycle.real (involution p h) f)
  intro M _ τ
  obtain ⟨W,p,z⟩ := ShellSign.always (UnitaryClock.encoded C) (UnitaryClock.shell C) l
    (UnitaryClock.localLaw C) τ M
  exact ⟨W,p,by rw [ShellSign.actual,ShellSign.positive,ShellSign.negative]; exact z⟩

theorem three (C : Model U) (e : dot x x=1) (r : Fin 3 → ℕ) :
    let v := LastSignal.success (SignWindow.run U x) (r 0) (r 1) (r 2)
    Achieves C x r v ∧ Ceiling C x r v := by
  have y := LastSignal.physical C e (r 0) (r 1) (r 2)
  have a : LastSignal.calendar (r 0) (r 1) (r 2) = r := by
    funext i; fin_cases i <;> rfl
  rw [a] at y
  obtain ⟨⟨M,_,k,u⟩,b⟩ := y
  exact ⟨⟨_,k,u⟩,b⟩

theorem central (u : BasisChange U) (e : dot x x=1) (C : Model U) (s t : ℕ) :
    let r := LastSignal.calendar s (s+t) (s+2*t)
    let v := center (SignWindow.run U x) t
    Achieves C x r v ∧ Ceiling C x r v := by
  have a := three C e (LastSignal.calendar s (s+t) (s+2*t))
  have b : LastSignal.success (SignWindow.run U x) s (s+t) (s+2*t) =
      center (SignWindow.run U x) t := by
    rw [LastSignal.success,LastSignal.center (SignWindow.clock u e)]
    rfl
  dsimp only
  rw [← b]
  exact a

end ClockNetwork.DateLimit
