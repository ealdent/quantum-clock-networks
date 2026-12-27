import Formal.ClockWitnessOptimal

/-!
Energy width and attainable guessing probability. Every
nonnegative slope parameter gives one sharp linear inequality.
The case zero corresponds to a perfectly readable memory.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {Y : Type} [Fintype Y] {d : ℕ} [NeZero d]

variable (a : ℝ)
def slopeAt (a : ℝ) (q : ZMod d) := 1 + a * cost q
def intercept (d : ℕ) [NeZero d] (a : ℝ) := inverseMean (d:=d) (slopeAt a)
def record (d : ℕ) [NeZero d] (a : ℝ) := memory (d:=d) (slopeAt a)

omit [NeZero d] in
theorem scale_base : slopeAt (d:=d) 0 = fun _ => 1 := by
  funext q
  rw [slopeAt,zero_mul,add_zero]

theorem scaled_mass (w : Tags d Y) :
    weightedMass (slopeAt a) (change w) = mass w + a * penalty w := by
  simp only [weightedMass,slopeAt,add_mul,one_mul,mul_assoc,sum_add_distrib,← mul_sum,
    penalty]
  rw [← fourier_mass w];rfl

variable (p : 0 ≤ a)
include p

theorem slope_pos (q : ZMod d) : 0 < slopeAt a q :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg p (cost_nn q))

theorem intercept_pos : 0 < intercept d a :=
  div_pos (sum_pos (fun i _ => inv_pos.mpr (slope_pos a p i)) univ_nonempty)
    (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))

theorem support_line (Q : Meter d Y) (w : Tags d Y) :
    score Q w ≤ intercept d a * (mass w + a * penalty w) := by
  rw [← scaled_mass];exact score_bound Q _ _ (slope_pos a p)

theorem unit_record : mass (record d a) = 1 :=
  memory_mass _ (slope_pos a p)

theorem on_line : score (pointer d).detector (record d a) =
    intercept d a * (1 + a * penalty (record d a)) := by
  rw [record,memory_score _ (slope_pos a p),scaled_mass,memory_mass _ (slope_pos a p)]
  rfl

omit p in
theorem full_record :
    score (pointer d).detector (record d 0) = 1 := by
  rw [record,scale_base,perfect]

end ClockNetwork.Witness
