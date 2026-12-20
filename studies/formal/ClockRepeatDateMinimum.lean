import Formal.ClockRepeatDatePhysical

/-!
If copies at a common date are permitted, the minimum number of independent inputs for strict improvement is four, including in dimension two.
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

def Improves (C : Model U) (x : X → ℂ) (t m : ℕ) : Prop :=
  ∃ (s : ℕ) (r : Fin m → ℕ), (∀ i, r i ∈ Set.Icc s (s+2*t)) ∧ ∃ M, Fits M ∧
    ∀ τ W, Allowed (UnitaryClock.total C) W →
      center (SignWindow.run U x) t < outcome C x (dates r) (-dates r) M τ W

theorem short (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X=d) (p : 2 ≤ d)
    (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m)
    {r : Fin m → ℕ} (h : ∀ i, r i ∈ Set.Icc s (s+2*(d-1))) (l : m < 4) :
    Ceiling C x r (center (SignWindow.run U x) (d-1)) := by
  have w := (LastWindow.shell u e C d₀ p).mp q
  rcases (by omega : m ≤ 2 ∨ m=3) with y|rfl
  · exact (DateLimit.few u e C r y).weaken (neutral w).le
  apply (DateLimit.three C e r).2.weaken
  rw [LastSignal.success,LastSignal.placement (SignWindow.clock u e) w.1 (by omega)
    (h 0) (h 1) (h 2)]
  split
  · exact le_rfl
  rw [zero_div,add_zero]
  exact (neutral w).le

theorem minimum (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X=d) (p : 2 ≤ d)
    (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m) :
    IsLeast {m | Improves C x (d-1) m} 4 := by
  constructor
  · obtain ⟨M,k,y⟩ := (best_schedule u e C d₀ p q 0).1
    refine ⟨_,_,inside 0 (d-1),M,k,?_⟩
    intro τ W h
    rw [y τ W h.1]
    exact better ((LastWindow.shell u e C d₀ p).mp q)
  rintro m ⟨s,r,g,M,k,y⟩
  by_contra! a
  obtain ⟨W,b,z⟩ := short u e C d₀ p q g a _ k.1 0
  exact (y 0 W b).not_ge z

end ClockNetwork.RepeatDate
