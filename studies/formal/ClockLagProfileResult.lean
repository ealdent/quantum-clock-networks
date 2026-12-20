import Formal.ClockLagProfilePositive
import Formal.ClockLagProfileNegative

/-!
The optimal small-spacing power for every prefix of the seven-step exam and every port cap. Six choices have a power penalty at the smallest feasible cap that disappears at fifteen ports.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagProfile
open Readout Resonance Register Offset Apparatus Grouped

open SevenSteps (family population radius valid value gap steps listed short rate)
open PortPoly (skew)
open LagShape (Domain Level Test Least Rate)
open LotList (row moment)
open scoped Real
variable {a e m n k N D : ℕ} {δ t p u : ℝ} {T : Set ℝ} {f g : ℝ → ℝ → ℝ}
variable {W : Fin 4 → Fin m → ℕ}

def degree (m n : ℕ) := if m = 6 ∧ n < 15 then 9 else min (m+2) 6

def power (m n : ℕ) := 2 * degree m n + 3

theorem ordered : PortCut.Ordered [1/10,4/5,3/10,3/5] := by
  norm_num [PortCut.Ordered,PortCut.Active,PortCut.minor,min_def,List.pairwise_cons]

theorem count : PortCut.changes (1/10) [4/5,3/10,3/5] = 3 := by
  norm_num [PortCut.changes,PortCut.side]

theorem lower (y : 0 < m) (v : Test family (ratios m) n k) : degree m n ≤ k := by
  have z : (ratios m).Nonempty := ⟨_,Set.mem_range_self (⟨0,y⟩:Fin m)⟩
  have w := LagShape.lower ordered z v
  rw [count] at w
  have j : 2 ≤ m → 4 ≤ k := by
    intro a
    by_contra! b
    exact block (n:=n) obstruction2 (shrink v a le_rfl (by omega))
  have q : 3 ≤ m → 5 ≤ k := by
    intro a
    by_contra! b
    exact block (n:=n) obstruction3 (shrink v a le_rfl (by omega))
  have g : 4 ≤ m → 6 ≤ k := by
    intro a
    by_contra! b
    exact block (n:=n) obstruction4 (shrink v a le_rfl (by omega))
  unfold degree
  split
  · by_contra! b
    exact exclude (n:=n) obstruction6 (by omega) (shrink v (by omega) le_rfl (by omega))
  omega

theorem upper (y : 0 < m) (l : m ≤ 7) (h : LotList.cost m ≤ n) :
    Test family (ratios m) n (degree m n) := by
  unfold degree
  split
  · exact shrink success6 (by omega) (by unfold LotList.cost at h;omega) le_rfl
  have u := LagShape.upper ordered (domain y l).positive
  rw [count] at u
  unfold LotList.cost at h
  by_cases j : 6 ≤ m
  · exact shrink u le_rfl (by omega) (by omega)
  interval_cases m
  · exact LagShape.raise success1 (by omega)
  · exact LagShape.raise success2 (by omega)
  · exact LagShape.raise success3 (by omega)
  · exact LagShape.raise success4 (by omega)
  · exact LagShape.raise success5 (by omega)

theorem optimum (y : 0 < m) (l : m ≤ 7) (h : LotList.cost m ≤ n) :
    Rate family (ratios m) n (power m n) :=
  LagShape.sharp (domain y l)
    ⟨upper y l h,fun _ b w => (Nat.not_lt.mpr (lower y w)) b⟩

theorem profile (y : 0 < m) (l : m ≤ 7) (n k : ℕ) :
    Rate family (ratios m) n k ↔ LotList.cost m ≤ n ∧ k = power m n := by
  constructor
  · intro r
    have b := (feasible y l n).mp ⟨k,r⟩
    exact ⟨b,LagShape.unique r (optimum y l b)⟩
  rintro ⟨b,rfl⟩
  exact optimum y l b

theorem six (n : ℕ) :
    Rate family (ratios 6) n 21 ↔ 13 ≤ n ∧ n ≤ 14 := by
  rw [profile (by decide) (by decide)]
  norm_num [power,degree,LotList.cost]
  split <;> omega

theorem improve (n : ℕ) :
    Rate family (ratios 6) n 15 ↔ 15 ≤ n := by
  rw [profile (by decide) (by decide)]
  norm_num [power,degree,LotList.cost]
  split <;> omega

end ClockNetwork.LagProfile
