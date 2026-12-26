import Formal.ClockWitnessFlat
import Formal.ClockWitnessMean

/-!
A readable third record costs a positive width of the additive
energy. This compares against every real center, including the
actual mean. No assumption on the memory Hamiltonian is needed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable {F : Operator (X × X)} {A B : Family (ZMod d) X} {E δ : ℝ}
variable (f : Ladder F A B E δ) (H : Operator Y) (Q : Meter d Y)

theorem full_penalty (w : Tags d Y) (h : score Q w = mass w) :
    penalty w = spread d * mass w := by
  have k : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  simp only [penalty,flat Q w h,← sum_mul,cost_sum]
  field_simp

include f
theorem perfect_cost (e : ℝ) (w : Tags d Y) (h : score Q w = mass w) :
    error (joined F H) (E+e) (state A B w) =
      memoryError H e w + δ^2 * (spread d * mass w) := by
  rw [variance _ _ _ _ _ f,full_penalty Q w h]

theorem width (hd : 1 < d) (u : (X × X) × Y → ℂ)
    (a : success A B u = weight u) (h : guess A Q u = weight u) (r : ℝ) :
    δ^2 * (spread d * weight u) ≤ error (joined F H) r u := by
  obtain ⟨w,rfl⟩ := (agrees_iff A B u hd).mp a
  rw [guess_score,state_mass] at h
  have b := perfect_cost f H Q (r-E) w h
  rw [add_sub_cancel] at b
  rw [b,state_mass]
  exact le_add_of_nonneg_left (memory_nonnegative ..)

theorem interaction (hd : 1 < d) (u : (X × X) × Y → ℂ)
    (a : success A B u = weight u) (h : guess A Q u = weight u)
    (V : Operator ((X × X) × Y)) (r : ℝ) (e : Eigen (joined F H + V) r u) :
    δ^2 * (spread d * weight u) ≤ weight (V u) := by
  have k : miss (joined F H) r u = -V u := by
    rw [miss,← show _ = (r:ℂ) • u from e,LinearMap.add_apply];abel
  have g := width f H Q hd u a h r
  simpa only [error,k,weight,Pi.neg_apply,Complex.normSq_neg] using g

end ClockNetwork.Witness
