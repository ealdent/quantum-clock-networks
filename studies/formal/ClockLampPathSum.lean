import Formal.ClockLampProfileReadout

/-!
A cutoff curve starts and ends at zero bias. Its successive
increments are the signed lamp differences in the intervening
groups. The two endpoints count in the total variation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampPath
open Readout Resonance Register Offset Apparatus Grouped

open LampProfile LampCut LampOrbit LampLimit FiniteDial Spectrum Storage
variable {n : ℕ} {A : Type} [Fintype A] {a d z : ℝ}

def step (y : Fin n → ℝ) (i : Fin (n+1)) :=
  Fin.snoc (α:=fun _ => ℝ) y 0 i - Fin.cons (α:=fun _ => ℝ) 0 y i

def path (v : Fin (n+1) → ℝ) (j : Fin n) := ∑ i, if i < j.succ then v i else 0

theorem balance (y : Fin n → ℝ) : ∑ i, step y i = 0 := by
  unfold step
  rw [sum_sub_distrib,Fin.sum_univ_castSucc,Fin.sum_univ_succ (fun i => Fin.cons 0 y i)]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.cons_zero,Fin.cons_succ,zero_add,add_zero,sub_self]

theorem accumulate (y : Fin n → ℝ) : path (step y) = y := by
  funext j
  unfold path step
  have sub (i : Fin (n+1)) (x z : ℝ) :
      (if i < j.succ then x-z else 0) =
      (if i < j.succ then x else 0)-(if i < j.succ then z else 0) := by
    split <;> simp
  simp_rw [sub]
  rw [sum_sub_distrib,Fin.sum_univ_castSucc,
    Fin.sum_univ_succ (fun i => if i < j.succ then Fin.cons 0 y i else 0)]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.cons_zero,Fin.cons_succ,ite_self,zero_add,
    add_zero,Fin.castSucc_lt_succ_iff,Fin.succ_lt_succ_iff,← sum_sub_distrib]
  have x (i : Fin n) : (if i ≤ j then y i else 0) - (if i < j then y i else 0) =
      if i = j then y i else 0 := by
    rcases lt_trichotomy i j with l|l|l
    · simp [l,l.le,l.ne]
    · simp [l]
    simp [not_le_of_gt l,not_lt_of_ge l.le,l.ne']
  simp [x]

end ClockNetwork.LampPath
