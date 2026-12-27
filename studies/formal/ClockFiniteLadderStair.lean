import Formal.ClockFiniteLadderCount

/-!
First shift level i by b^i divided by K b^d.
The shift is rational, positive and less than 1/K.
Each sum of fewer than b entries resolves occupations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteLadder
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}


def stair (b K : ℕ) (i : Fin d) : ℝ := (label b K i : ℝ) / scale d b K

theorem positive (d : ℕ) (p : 0 < K) (g : 1 < b) : (0:ℝ) < scale d b K := by
  have q : 0 < b := by omega
  exact_mod_cast (show 0 < scale d b K by unfold scale;positivity)

theorem shift (i : Fin d) (p : 0 < K) (g : 1 < b) :
    stair b K i = (i.val:ℝ) + (b:ℝ)^i.val / scale d b K := by
  have q := positive d p g
  rw [stair,label,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,add_div,
    mul_div_cancel_right₀ _ q.ne',add_comm]

theorem near (p : 0 < K) (g : 1 < b) (i : Fin d) :
    (i.val:ℝ) < stair b K i ∧ stair b K i < (i.val:ℝ) + 1/K := by
  have h := positive d p g
  have a : (1:ℝ) < b := by exact_mod_cast g
  have q := pow_lt_pow_right₀ a i.isLt
  rw [shift i p g]
  refine ⟨lt_add_of_pos_right _ (by positivity),add_lt_add_left ?_ _⟩
  rw [div_lt_div_iff₀ h (by positivity),one_mul,scale,Nat.cast_mul,Nat.cast_pow,mul_comm]
  exact mul_lt_mul_of_pos_left q (by positivity)

theorem strict (d : ℕ) (p : 0 < K) (g : 1 < b) :
    StrictMono (stair (d:=d) b K) :=
  increasing (near p g) ((div_le_one (by positivity)).mpr (by exact_mod_cast p))

theorem decode {x y : I → Fin d} (a : 0 < d) (p : 0 < K) (g : 1 < b)
    (u : Fintype.card I < b)
    (e : PhaseDrift.frequency (stair b K) x = PhaseDrift.frequency (stair b K) y) :
    PhaseDrift.counts x = PhaseDrift.counts y := by
  have v := positive d p g
  simp only [PhaseDrift.frequency,stair,← sum_div,div_left_inj' v.ne'] at e
  apply occupation x y a u p
  exact_mod_cast e

end ClockNetwork.FiniteLadder
