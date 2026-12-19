import Formal.ClockObserve

/-!
A six-clock example with four colors, fair settings and slightly
imperfect records. The statistic uses only memory probabilities.
No postselection on the two completion flags is needed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Bell

open EdgeBell
local instance : Fact (2 < 6) := ⟨by decide⟩

def calibration := EdgeBell.simple 6 (by decide)
def ready := coin (199/200) (by norm_num) (by norm_num)
def report := steady (0:ZMod 6) calibration fair fair ready ready (q:=4)

theorem six_threshold {r s : Ket Bool} {w : Book 6 4}
    (k : steady (0:ZMod 6) calibration fair fair r s w) :
    2 < statistic w ↔ 384/389 < prob r true * prob s true := by
  rw [score (by decide) k free_fair free_fair,calibration,EdgeBell.six]
  constructor <;> intro d <;> linarith

theorem possible : ∃ w, report w :=
  exists_state _ _ _ _ _ _ (by decide)

variable {w : Book 6 4} (k : report w)
include k

theorem unbiased (a b : Bool) : settings w a b = 1/4 := by
  rw [weights (by decide) k,uniform,uniform]
  norm_num

theorem six_score : statistic w = 15404789/7680000 := by
  rw [score (by decide) k free_fair free_fair,calibration,EdgeBell.six,ready,loaded]
  norm_num

theorem six_violation : 2 < statistic w := by
  rw [six_score k]
  norm_num

theorem six_excludes (Y : Type) [Fintype Y] : IsEmpty (Account Y w) := by
  constructor
  intro a
  exact (six_violation k).not_ge ((le_abs_self _).trans (local_bound w a))

theorem reset (a b : Bool) (x y : Reply) (z : Book 6 4)
    (d : steady 0 calibration (clamp a) (clamp b) ready ready z) :
    4*seen a b x y w = seen a b x y z := by
  have h := intervention (by decide) k a b x y (free_fair _) (free_fair _) d
  rw [unbiased k] at h
  linarith

end ClockNetwork.Notebook
