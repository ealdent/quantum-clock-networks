import Formal.ClockDateLimitCompression

/-!
Exact four-port optimum for independent stationary pairs with an unknown real starting phase. An energy-preserving common frame already suffices for the upper bound.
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

def Achieves (C : Model U) (x : X → ℂ) (r : Fin m → ℕ) (v : ℝ) :=
  ∃ M, Fits M ∧ ∀ τ W, BasisChange W → outcome C x (dates r) (-dates r) M τ W = v

def Ceiling (C : Model U) (x : X → ℂ) (r : Fin m → ℕ) (v : ℝ) :=
  ∀ M, Effect M → ∀ τ, ∃ W, Allowed (total C) W ∧ outcome C x (dates r) (-dates r) M τ W ≤ v

theorem Ceiling.weaken {w : ℝ} (h : Ceiling C x r v) (k : v ≤ w) : Ceiling C x r w := by
  intro M y τ
  obtain ⟨W,a,b⟩ := h M y τ
  exact ⟨_,a,b.trans k⟩

theorem physical {r : Fin 4 → ℕ}
    (h : FourDates.Value (SignWindow.run U x ∘ r) (SignWindow.run Uᴴ x ∘ r) v)
    (C : Model U) : Achieves C x r v ∧ Ceiling C x r v := by
  obtain ⟨M,k,y⟩ := (h _ _ (UnitaryClock.encoded C)).1
  constructor
  · refine ⟨M,k,fun τ W a => ?_⟩
    rw [ShellSign.actual,ShellSign.positive,ShellSign.negative,ShellSign.score]
    exact y _ (UnitaryAverage.compose a (UnitaryClock.shift _ τ))
  intro N z τ
  obtain ⟨W,u,b⟩ := transfer (UnitaryClock.encoded C) (UnitaryClock.shell C) h.original
    N z (UnitaryClock.localLaw C) τ
  exact ⟨W,u,by rw [ShellSign.actual,ShellSign.positive,ShellSign.negative]; exact b⟩

theorem shell {r : Fin 4 → ℕ} (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X = d) (p : 2 ≤ d) (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m)
    (h : Inside r s (d-1)) :
    let f := SignWindow.run U x
    let t := d-1
    let w := prediction f r s t
    (Achieves C x r w ∧ Ceiling C x r w) ∧
    w ≤ center f t ∧ (w = center f t ↔ Covers r s t) := by
  have y := (LastWindow.shell u e C d₀ p).mp q
  have a := SignWindow.clock u e
  have b := SignWindow.opposite u e
  have z := SignWindow.mirror u e
  have k := (LastWindow.classification a b z (by omega : Fintype.card X ≤ d-1+1)
    (by omega)).mpr y
  have j := FourDates.all a b z (by omega) (by omega) k h
  exact ⟨physical j.1 C,j.2⟩

end ClockNetwork.DateLimit
