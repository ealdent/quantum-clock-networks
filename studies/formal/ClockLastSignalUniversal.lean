import Formal.ClockLastSignalLocus

/-!
The complete first-window experiment with exactly three inputs. The upper bound is over all clocks attaining the cutoff and every choice of three dates, including repeats and shifts.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastSignal
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}

def best (d : ℕ) := 1/2 + LateSign.peak d / Real.sqrt 3

def OptimalShape (f : ℕ → X → ℂ) (t : ℕ) :=
  ‖lag f t‖ = stay (t+1) ∧ (triangle f t t).re = ‖lag f t‖^4

theorem bound (u : Orbit f) (q : Gap f t) (p : 0 < t) (h : Fintype.card X ≤ t+1)
    (a : i ∈ Set.Icc s (s+2*t)) (b : j ∈ Set.Icc s (s+2*t)) (c : k ∈ Set.Icc s (s+2*t)) :
    signal f i j k ≤ LateSign.peak (t+1) ∧ (signal f i j k = LateSign.peak (t+1) ↔
      Covers s t i j k ∧ OptimalShape f t) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  obtain ⟨_,_,_,_,r⟩ := LastWindow.model u h q
  rw [placement u q p a b c]
  split
  · rename_i y
    rw [and_iff_right y]
    exact ⟨maximum r,observable r⟩
  rename_i y
  have v := positive (show 0 < n+1+1 by omega)
  exact ⟨v.le,iff_of_false v.ne (fun m => y m.1)⟩

theorem scores (u : Orbit f) (q : Gap f t) (p : 0 < t) (h : Fintype.card X ≤ t+1)
    (a : i ∈ Set.Icc s (s+2*t)) (b : j ∈ Set.Icc s (s+2*t)) (c : k ∈ Set.Icc s (s+2*t)) :
    success f i j k ≤ best (t+1) ∧ (success f i j k = best (t+1) ↔
      Covers s t i j k ∧ OptimalShape f t) := by
  have r : 0 < Real.sqrt 3 := by positivity
  rw [success,best,add_le_add_iff_left,div_le_div_iff_of_pos_right r,add_right_inj,
    div_left_inj' r.ne']
  exact bound u q p h a b c

theorem universal (u : Orbit f) (v : Orbit g) (r : Mirror f g)
    (d₀ : Fintype.card X = d) (p : 2 ≤ d) (q : Delayed f g (d-1))
    (a : i ∈ Set.Icc s (s+2*(d-1))) (b : j ∈ Set.Icc s (s+2*(d-1)))
    (c : k ∈ Set.Icc s (s+2*(d-1))) :
    CycleMaximum.Exact (inputs f i j k) (inputs g i j k) (success f i j k) ∧
    success f i j k ≤ best d ∧ (success f i j k = best d ↔
      Covers s (d-1) i j k ∧ OptimalShape f (d-1)) := by
  have l := LastWindow.required u v (by omega) q
  have y := scores u l (by omega) (by omega) a b c
  rw [show d-1+1 = d by omega] at y
  exact ⟨optimum u v r i j k,y⟩

theorem useful (u : Orbit f) (q : Witness f t) (p : 0 < t)
    (a : i ∈ Set.Icc s (s+2*t)) (b : j ∈ Set.Icc s (s+2*t)) (c : k ∈ Set.Icc s (s+2*t)) :
    1/2 < success f i j k ↔ Covers s t i j k := by
  rw [success,placement u q.1 p a b c,lt_add_iff_pos_right]
  have e := abs_pos.mpr q.2
  split <;> simp_all [show 0 < Real.sqrt 3 by positivity]

end ClockNetwork.LastSignal
