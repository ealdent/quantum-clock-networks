import Formal.ClockFourDatesLayouts

/-!
Sort the two internal dates relative to the midpoint. Dates in the same half give a triangle and a fourth label, and dates on opposite sides give an alternating cycle.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FourDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open SparseCycle (Best Isolated amplitude)
open SignWindow (Orbit lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X]
variable {U V : Mat X} {x y : X → ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {z w : ℂ} {n m i j k t d l s : ℕ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)} {r : Fin 4 → ℕ}
local instance (priority := 2000) : DecidableEq (Fin 4) := fun i j => Classical.propDecidable (i=j)

open FrameShell (Iso)
open ShellSign (record)
variable {Y : Type} [Fintype Y] {E : Matrix Y X ℂ} {v : ℝ}


theorem single (u : Orbit f) (q : Gap f t) (p : 0 < i) (e : i < 2*t) (s : ℕ) :
    LastSignal.success f s (s+i) (s+2*t) = if i=t then center f t else 1/2 := by
  rw [LastSignal.success,LastSignal.ordered u q (by omega) (s:=s) le_rfl
      (by omega) (by omega) le_rfl]
  by_cases h : i=t
  · rw [if_pos h,if_pos (by unfold LastSignal.Covers;omega)]
    rfl
  rw [if_neg h,if_neg (by unfold LastSignal.Covers;omega),zero_div,add_zero]

theorem endpoints (c : Coordinates f n w a b z) (y : Orbit g) (m : Mirror f g)
    (q : Gap f (n+1)) (h : r ∘ σ = ![s,s+i,s+j,s+2*(n+1)])
    (p : 0 < i) (e : i < j) (l : j < 2*(n+1)) :
    Value (f ∘ r) (g ∘ r) (score f (n+1) i j) := by
  have u := c.source
  by_cases d : j ≤ n+1
  · have v : r ∘ (σ * earlier) = ![s,s+j,s+2*(n+1),s+i] := by
      change (r ∘ σ) ∘ earlier = _
      rw [h]
      funext k; fin_cases k <;> rfl
    have a₁ := append u y m v (LastWindow.quiet u q (by omega) (by omega))
      (rear u q (by omega) (by omega))
    rw [single u q (by omega) l] at a₁
    rw [score]
    by_cases g : j=n+1
    · rw [if_pos (by omega)]
      rwa [if_pos g] at a₁
    rw [if_neg (by omega),ratio,if_pos (by omega),zero_mul,zero_div,add_zero]
    rwa [if_neg g] at a₁
  by_cases d' : n+1 ≤ i
  · have v : r ∘ (σ * later) = ![s+2*(n+1),s+i,s,s+j] := by
      change (r ∘ σ) ∘ later = _
      rw [h]
      funext k; fin_cases k <;> rfl
    have a₁ := append u y m v (rear u q (by omega) (by omega))
      (LastWindow.quiet u q (by omega) (by omega))
    have b₁ : LastSignal.success f (s+2*(n+1)) (s+i) s = LastSignal.success f s (s+i) (s+2*(n+1)) := by
      rw [LastSignal.success,LastSignal.success,LastSignal.swap,LastSignal.rotate,LastSignal.rotate]
    rw [b₁,single u q p (by omega)] at a₁
    rw [score]
    by_cases g : i=n+1
    · rw [if_pos (by omega)]
      rwa [if_pos g] at a₁
    rw [if_neg (by omega),ratio,if_pos (by omega),zero_mul,zero_div,add_zero]
    rwa [if_neg g] at a₁
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n+1 ≤ j)
  have v : r ∘ (σ * sides) = span s (n+1) i j := by
    change (r ∘ σ) ∘ sides = _
    rw [h]
    funext k; fin_cases k <;> rfl
  exact opposite c y m q v p (by omega) (by omega) (by omega)

end ClockNetwork.FourDates
