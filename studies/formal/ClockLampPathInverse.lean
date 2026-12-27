import Formal.ClockLampPathSum

/-!
For a balanced profile the partial sums determine the individual
group differences, including the first and last.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampPath
open Readout Resonance Register Offset Apparatus Grouped

open LampProfile LampCut LampOrbit LampLimit FiniteDial Spectrum Storage
variable {n : ℕ} {A : Type} [Fintype A] {a d z : ℝ}

theorem recover {x : Fin (n+1) → ℝ} (h : ∑ i, x i = 0) :
    step (path x) = x := by
  have prev (i : Fin (n+1)) : Fin.cons (α:=fun _ => ℝ) 0 (path x) i =
      ∑ k, if k < i then x k else 0 := by
    cases i using Fin.cases with
    | zero => simp
    | succ j => rw [Fin.cons_succ]; rfl
  have current (i : Fin (n+1)) : Fin.snoc (α:=fun _ => ℝ) (path x) 0 i =
      ∑ k, if k ≤ i then x k else 0 := by
    cases i using Fin.lastCases with
    | last => simp [Fin.le_last,h]
    | cast j => simp [path,Fin.le_castSucc_iff]
  funext i
  rw [step,current,prev,← sum_sub_distrib]
  have m (k : Fin (n+1)) : (if k ≤ i then x k else 0) - (if k < i then x k else 0) =
      if k = i then x k else 0 := by
    rcases lt_trichotomy k i with t|t|t
    · simp [t,t.le,t.ne]
    · simp [t]
    simp [not_le_of_gt t,not_lt_of_ge t.le,t.ne']
  simp [m]

end ClockNetwork.LampPath
