import Formal.ClockReservoirVisibility

/-!
A small additional diagonal response turns loss of
coherence into a uniform guess. The retained signal
is controlled explicitly by the reference overlap.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {m : ℕ} [NeZero m] (t : ℝ) (u : 0 ≤ t) (v : t ≤ 1)
def bill (m : ℕ) := t + (m:ℝ)*(1-t)
def share (m : ℕ) := 1 / bill t m
def signal (m : ℕ) := share t m * t
def dust (m : ℕ) := share t m * (1-t)
theorem size : 1 ≤ (m:ℝ) := by exact_mod_cast NeZero.one_le
theorem count_pos : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos _
include v
theorem funded : 1 ≤ bill t m := by
  rw [bill]
  nlinarith only [v,size (m:=m)]
theorem available : 0 < bill t m := zero_lt_one.trans_le (funded t v)
theorem share_iv : share t m ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨one_div_pos.mpr (available t v),(div_le_one (available t v)).mpr (funded t v)⟩
theorem dust_nn : 0 ≤ dust t m :=
  mul_nonneg (share_iv t v).1.le (sub_nonneg.mpr v)
theorem balance : signal t m + (m:ℝ)*dust t m = 1 := by
  rw [signal,dust,mul_left_comm (m:ℝ),← mul_add,share]
  exact one_div_mul_cancel (available t v).ne'
theorem dust_eq : dust t m = (1-signal t m)/m := by
  rw [eq_div_iff count_pos.ne']
  linarith only [balance (m:=m) t v]
theorem lost : 1-signal t m ≤ m*(1-t) := by
  have c : dust t m ≤ 1-t := mul_le_of_le_one_left (sub_nonneg.mpr v) (share_iv t v).2
  linarith only [balance (m:=m) t v,mul_le_mul_of_nonneg_left c (count_pos (m:=m)).le]
include u in
theorem signal_iv : signal t m ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (share_iv t v).1.le u,
    (mul_le_of_le_one_left u (share_iv t v).2).trans v⟩

end ClockNetwork.Reservoir
