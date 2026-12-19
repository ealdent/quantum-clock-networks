import Formal.ClockWallTilt

/-!
Combine the energy and observable limits on the very same sequence
of frustrated rings with internal qubits. The event is read jointly
at opposite endpoints, without conditioning on activity or input.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

open Filter Topology

variable {N Q M : ℕ → ℕ} [∀ k, NeZero (N k)] [∀ k, Fact (2 < N k)] [∀ k, NeZero (Q k)]
variable (growth : Tendsto M atTop atTop)
    (w : ∀ k, (N k : ZMod (Q k)) ≠ 0)
    (p : ∀ k, N k = 2*M k) (i j : ∀ k, ZMod (N k))
    (e : ∀ k, i k ≠ j k) (d : ∀ k, pos (i k) (j k) = M k)
include growth w p

theorem scaled_price :
    Tendsto (fun k => (N k:ℝ)^4 *
      joint (Program.forward (graph (N k)) (i k)) (fair _) (rampState (i k) (Q k)))
      atTop (𝓝 24) := by
  refine (cost_limit.comp growth).congr' (Eventually.of_forall fun k => ?_)
  dsimp only [Function.comp_apply]
  rw [ramp_price (w k) _ (p k),p]

include e d

theorem opposite_tilt :
    Tendsto (fun k => report (rampState (i k) (Q k)) (arrival (Q k) (i k) (j k)))
      atTop (𝓝 (1/80)) := by
  have k := (biased_limit growth p i j e d).div_const 2
  norm_num at k
  refine k.congr' (Eventually.of_forall fun m => ?_)
  have z : observed (i m) (j m) false = 0 := by
    rw [observed,tilted_count (e m) (p m) (d m),if_neg (by decide),zero_div]
  dsimp only
  rw [z,sub_zero,ramp_event (w m)]

theorem opposite_ground (u : ∀ k, Wave (N k) (Q k) Bool) (unit : ∀ k, mass (u k) = 1)
    (zero : ∀ k, joint (Program.forward _ (i k)) (fair _) (u k) = 0) :
    Tendsto (fun k => report (u k) (arrival (Q k) (i k) (j k)))
      atTop (𝓝 (1/24)) := by
  have a : Tendsto N atTop atTop := (double_growth.comp growth).congr'
    (Eventually.of_forall fun k => (p k).symm)
  have r : Tendsto (fun k => (pos (i k) (j k):ℝ) / N k) atTop (𝓝 (1/2)) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
    have g : (0:ℝ) < M k := by rw [← d]; exact_mod_cast pos_positive (e k)
    dsimp only
    rw [d,p]; push_cast; field_simp
  have k := ((rate_limit a r (Eventually.of_forall fun k => (pos_lt (i k) (j k)).le)).1).div_const 2
  norm_num at k
  refine k.congr' (Eventually.of_forall fun m => ?_)
  dsimp only
  rw [visible_ground _ _ (w m) _ (fun s v => s (i m) = true ∧ outputs (j m) v)
    _ (fun _ _ _ => Iff.rfl) (unit m) (zero m)]
  exact (internal (e m)).2.2.2.1.symm

end ClockNetwork.Wall
