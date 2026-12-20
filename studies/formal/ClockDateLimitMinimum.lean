import Formal.ClockDateLimitShort

/-!
Among deterministic schedules with one independent input per distinct date, five are necessary and sufficient to improve strictly on the optimal triple in the first informative window.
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

def Schedule (r : Fin m → ℕ) (s t : ℕ) :=
  Function.Injective r ∧ ∀ i, r i ∈ Set.Icc s (s+2*t)

theorem bound (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X = d) (p : 2 ≤ d) (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m)
    (h : Schedule r s (d-1)) (l : m ≤ 4) :
    Ceiling C x r (center (SignWindow.run U x) (d-1)) := by
  rcases (by omega : m ≤ 2 ∨ m=3 ∨ m=4) with a|rfl|rfl
  · apply (few u e C r a).weaken
    exact le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
  · have w := (LastWindow.shell u e C d₀ p).mp q
    apply (three C e r).2.weaken
    rw [LastSignal.success,LastSignal.placement (SignWindow.clock u e) w.1 (by omega)
      (h.2 0) (h.2 1) (h.2 2)]
    split
    · exact le_rfl
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (abs_nonneg _) (by positivity))
  have z := shell u e C d₀ p q (r:=r) (s:=s) h
  exact z.1.2.weaken z.2.1

def Improves (C : Model U) (x : X → ℂ) (t m : ℕ) : Prop :=
  ∃ (s : ℕ) (r : Fin m → ℕ), Schedule r s t ∧ ∃ M, Fits M ∧
    ∀ τ W, Allowed (total C) W →
      center (SignWindow.run U x) t < outcome C x (dates r) (-dates r) M τ W

theorem necessary (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X = d) (p : 2 ≤ d) (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m)
    (y : Improves C x (d-1) m) : 5 ≤ m := by
  obtain ⟨s,r,h,M,k,a⟩ := y
  by_contra l
  obtain ⟨W,b,z⟩ := bound u e C d₀ p q h (by omega) _ k.1 0
  exact (a 0 W b).not_ge z

theorem sufficient (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X = d) (p : 3 ≤ d) (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m) :
    Improves C x (d-1) 5 := by
  obtain ⟨a,b⟩ := FiveDates.inside (show 0 < 1 by omega) (show 1 < d-1 by omega)
  obtain ⟨M,k,w⟩ := (FiveDates.separation u e C d₀ p q).2 1 (by omega) (by omega)
  refine ⟨0,_,⟨a,fun i => ⟨Nat.zero_le _,by simpa only [zero_add] using b i⟩⟩,M,k,?_⟩
  intro τ W h
  rw [w τ W h.1]
  have g := (LastWindow.shell u e C d₀ (by omega)).mp q
  obtain ⟨n,j⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d-1 ≠ 0)
  rw [j] at g ⊢
  obtain ⟨_,_,_,_,c⟩ := LastWindow.model (SignWindow.clock u e) (by omega) g.1
  exact FiveDates.better c g

theorem minimum (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X = d) (p : 3 ≤ d) (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m) :
    IsLeast {m | Improves C x (d-1) m} 5 :=
  ⟨sufficient u e C d₀ p q,fun _ => necessary u e C d₀ (by omega) q⟩

end ClockNetwork.DateLimit
