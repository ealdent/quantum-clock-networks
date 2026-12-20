import Formal.ClockFiveDatesShell

/-!
At either optimum for the three-port problem the extra two dates beat the universal three-port ceiling. The six-dimensional separation is exact.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiveDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open CycleProbe (omega)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {x y : X → ℂ} {z w : ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {n m i j k t d : ℕ}
local instance (priority := 2000) : DecidableEq (Fin 5) :=
  fun i j => Classical.propDecidable (i=j)
variable {r s : Fin 5 → X → ℂ}
variable {M : Operator (Fin 5 → X)}
open SignWindow (Orbit lag)
open LastWindow (Coordinates Witness Gap)
open LateSign (echo)
variable {l : ℕ}

def benchmark (d : ℕ) := 1/2 + (1+2/((d:ℝ)+2)/9)*LateSign.peak d / Real.sqrt 3

theorem benchmark_value (u : BasisChange U) (e : dot x x = 1)
    (k : Fintype.card X = n+2) (h : LastForm.Top U x n) :
    score (SignWindow.run U x) (n+1) = benchmark (n+2) := by
  rw [score,boost,h.2,(h.shape u e k).1,benchmark,LateSign.stay,
    Real.sq_sqrt (by positivity)]
  have y : 1-((n+2:ℕ):ℝ)/(((n+2:ℕ):ℝ)+2)=2/(((n+2:ℕ):ℝ)+2) := by
    field_simp
    ring
  rw [y]

theorem above (p : 0 < d) : LastSignal.best d < benchmark d := by
  rw [LastSignal.best,benchmark,add_lt_add_iff_left,
    div_lt_div_iff_of_pos_right (by positivity : 0 < Real.sqrt 3)]
  exact lt_mul_of_one_lt_left (LastSignal.positive p) (lt_add_of_pos_right _ (by positivity))

theorem attained (d : ℕ) (p : 3 ≤ d) :
    ∃ (X : Type) (_ : Fintype X) (U : Mat X) (x : X → ℂ) (C : UnitaryClock.Model U),
      Fintype.card X = d ∧ BasisChange U ∧ dot x x = 1 ∧
      (∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m) ∧ LastSignal.best d < benchmark d ∧
      (∀ j, 0 < j → j < d-1 → Achievable C x (d-1) j (benchmark d)) := by
  obtain ⟨n,y⟩ := Nat.exists_eq_add_of_le (show 2 ≤ d by omega)
  have dn : d = n+2 := by omega
  rw [dn] at p ⊢
  obtain ⟨u,r,_⟩ := LastForm.representatives n
  obtain ⟨C⟩ := UnitaryClock.realize u
  have k := LateSign.size n
  have e := LateSign.ready n
  have h : ∀ m, ShellSign.window C (LateSign.start n) m ↔ 2*(n+2)-1 ≤ m := by
    intro m
    rw [ShellSign.integer C e]
    exact r.threshold u e k m
  refine ⟨_,_,_,_,C,k,u,e,h,above (by omega),?_⟩
  rw [← benchmark_value u e k r]
  exact (separation u e C k p h).2

theorem six : benchmark 6 = 1/2 + 37 * Real.sqrt 3 / 1024 ∧
    0.56258386707 < benchmark 6 ∧ benchmark 6 < 0.56258386708 := by
  have e := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h : benchmark 6 = 1/2 + 37 * Real.sqrt 3 / 1024 := by
    rw [benchmark,LateSign.six,add_right_inj]
    push_cast
    field_simp
    nlinarith
  rw [h]
  have p : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  exact ⟨rfl,by nlinarith,by nlinarith⟩

end ClockNetwork.FiveDates
