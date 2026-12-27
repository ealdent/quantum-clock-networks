import Formal.ClockWitnessExact

/-!
A numerical enclosure using rational arithmetic alone.
One parameter gives a feasible preparation and the same
parameter supplies a supporting line for every competitor.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

def near : ℝ := 32950891/1000000
theorem near_pos : 0 ≤ near := by norm_num [near]

theorem six_sum (f : ℝ → ℝ) :
    ∑ q : ZMod 6, f (capacity q) =
      f 1 + f (5/6) + f (4/6) + f (3/6) + f (4/6) + f (5/6) := by
  simp only [capacity,count,Nat.cast_ofNat]
  rw [index_sum (d:=6) (fun i => f (((max i (6-i):ℕ):ℝ) / 6))]
  norm_num [sum_range_succ]

def reciprocal (a c : ℝ) := (c⁻¹ + a*(c⁻¹-1))⁻¹

set_option maxHeartbeats 1600000 in
theorem six_value :
    99/100 ≤ accuracy 6 near ∧ 30946712/100000000 ≤ optimum 6 near ∧
    factor 6 near * (1+near*(1-99/100)) ≤ 30946713/100000000 := by
  rw [optimal_score near_pos,agreement_formula]
  have g : factor 6 near = (∑ q : ZMod 6, reciprocal near (capacity q)) / 6 := by
    rw [factor,inverseMean,Nat.cast_ofNat];rfl
  have k : lengthSq (d:=6) (price near) / size 6 near =
      (∑ q : ZMod 6, reciprocal near (capacity q)^2) /
        (∑ q : ZMod 6, (capacity q)⁻¹ * reciprocal near (capacity q)^2) := rfl
  rw [k,g,six_sum (reciprocal near),six_sum (fun x => reciprocal near x ^ 2),
    six_sum (fun x => x⁻¹ * reciprocal near x ^ 2)]
  norm_num [reciprocal,near]

end ClockNetwork.Witness
