import Formal.ClockVisibilitySix
import Formal.ClockWallMeter

/-!
High agreement can itself exclude a common orbit, even
without testing a single off-diagonal density element. The
six-site witness is strict by a rational amount.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

variable (p : ℝ) (P Q : Dial n q) (e : (n:ZMod q) ≠ 0)
include e

theorem excess_excludes (a : 0 ≤ p) (d : p ≤ 1)
    (k : (1+max p (1-p))/n < success p P Q) :
    ¬ Follows (givenAt p P) :=
  fun h => k.not_ge (guess_bound p P Q e h a d)

theorem wall_excess :
    (1+max p (1-p))/n < success p (wallMeter n q) (wallMeter n q) ↔
      max p (1-p) < visibility n := by
  have h : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [wall_score p e,div_lt_div_iff_of_pos_right h,add_lt_add_iff_left]

omit e in
theorem eventually_excess {N : ℕ → ℕ} [∀ k, NeZero (N k)] [∀ k, Fact (2 < N k)]
    (g : Filter.Tendsto N Filter.atTop Filter.atTop) (a : 0 < p) (b : p < 1) :
    ∀ᶠ k in Filter.atTop, max p (1-p) < visibility (N k) :=
  (visibility_limit g).eventually (lt_mem_nhds (max_lt b (by linarith)))

omit e
variable [Fact (2 < 6)] (d : (6:ZMod q) ≠ 0)
include d

theorem equal_six : IsGreatest (synchronizations (1/2) 6 q) (1/4) := by
  have h := best_guess (1/2) (n:=6) (q:=q) (by exact_mod_cast d) (by norm_num) (by norm_num)
  norm_num at h
  exact h

theorem forward_six : IsGreatest (synchronizations 1 6 q) (1/3) := by
  have h := best_guess 1 (n:=6) (q:=q) (by exact_mod_cast d) (by norm_num) (by norm_num)
  norm_num at h
  exact h

theorem six_separation (R S : Dial 6 q) (h : Follows (givenAt (1/2) R)) :
    success (1/2) R S ≤ 1/4 ∧
      1/4 + 1/588 ≤ success (1/2) (wallMeter 6 q) (wallMeter 6 q) := by
  have k : ((6:ℕ):ZMod q) ≠ 0 := by exact_mod_cast d
  constructor
  · have z := guess_bound (1/2) R S k h (by norm_num) (by norm_num)
    norm_num at z
    exact z
  rw [wall_score _ k]
  push_cast
  linarith [six_visibility]

end ClockNetwork.Resonance
