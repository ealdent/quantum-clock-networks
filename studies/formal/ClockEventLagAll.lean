import Formal.ClockEventLagOptimal

/-!
All group sizes at once give the same sharp bound
as the nearest split to half. This guarantees perfect
offset reading exactly at the price for perfect pairs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (L : Model d X Y) (r : Y → ℂ) (h : weight r = 1)
variable (M : ZMod d → Operator (Space d X × Y)) (ε : ℝ) (b : 0 ≤ ε)
variable (k : ℕ) (u : 0 < k) (v : k < d)
local notation "ρ" => fraction d k

theorem max_fee (j : ℕ) : fee L (fraction d j) ≤ charge L :=
  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (highest j)) (by positivity)

include d2 u v in
theorem at_one : top L ε k = 1 ↔ fee L ρ ≤ ε := by
  have z := fee_pos L _ (spread_pos k u v)
  have a : 0 < (d:ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < d by omega))
  rw [top,div_eq_iff pos_d.ne',one_mul]
  constructor
  · intro g
    have q : 1 ≤ rate L ε k := by nlinarith only [g,a]
    simpa only [one_mul] using (le_div_iff₀ z).mp (q.trans (min_le_right _ _))
  intro g
  have w : 1 ≤ ε / fee L ρ := (le_div_iff₀ z).mpr (by rwa [one_mul])
  rw [rate,min_eq_left w];ring

include d2 b
theorem all_accepted : lagTest L (reportLag (rate L ε (d/2)) d X Y) ε := by
  obtain ⟨a,g,w⟩ := share L ε b (d/2) (by omega) (by omega)
  refine ⟨normalized _,fun S => priced L ε _ a g S ?_⟩
  exact (mul_le_mul_of_nonneg_left (max_fee L S.card) a).trans w

include h in
theorem best : IsGreatest {z | ∃ N, lagTest L N ε ∧ score L r N = z} (top L ε (d/2)) := by
  refine ⟨⟨_,all_accepted d2 L ε b,achieved L r ε _ h⟩,?_⟩
  rintro _ ⟨N,m,rfl⟩
  exact upper d2 L r h N ε b _ (by omega) (by omega) (all_sizes L N ε (d/2) m)

include h in
theorem lag_perfect : (∃ N, lagTest L N ε ∧ score L r N = 1) ↔ charge L ≤ ε := by
  obtain ⟨⟨N,m,w⟩,j⟩ := best d2 L r h ε b
  have g : top L ε (d/2) = 1 ↔ charge L ≤ ε := at_one d2 L ε _ (by omega) (by omega)
  constructor
  · intro k
    apply g.mp
    rw [← w]
    exact le_antisymm (score_upper L r h N (fun i => ((all_sizes L N ε 1 m).2.1 i).1))
      ((j k).trans w.ge)
  intro k
  exact ⟨N,m,w.trans (g.mpr k)⟩

end ClockNetwork.Event
