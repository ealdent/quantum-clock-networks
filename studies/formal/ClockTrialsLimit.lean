import Formal.ClockTrialsOpen

/-!
Every answer obtainable with pointwise strict advantage
is constant along a continuous path of valid inputs. Even
a one-sided limit of inputs with a fixed answer must have
the same answer, provided the limit is an allowed input.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ClockTrials
open Readout Resonance Register Offset Apparatus Grouped

variable {J Y A : Type} {ε : ℝ}
variable {x : Table J} {F : Law J Y} {k : ℕ} {u v : Y}
open Filter Topology
variable {data : A → Table J} {task : A → Y}

theorem Better.limit (w : Better data task) (g : ∀ a, Valid (data a))
    (a : A) (y : Y) (l : ∀ ε : ℝ, 0 < ε → ∃ b, task b = y ∧
      ∀ j s, |data b j s - data a j s| ≤ ε) : task a = y := by
  obtain ⟨D,H⟩ := w
  choose b p r using fun n : ℕ => l (1/((n:ℝ)+1)) (by positivity)
  have c : Tendsto (fun n => data (b n)) atTop (𝓝 (data a)) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun s => ?_
    rw [Metric.tendsto_nhds]
    intro ε d
    exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds d)).mono
      fun n t => by rw [Real.dist_eq]; exact (r n j s).trans_lt t
  obtain ⟨n,k⟩ := (c.eventually ((open_majority D (task a)).eventually_mem (H a))).exists
  exact (unique (g _) k (H (b n))).trans (p n)

theorem Better.path (w : Better data task) (g : ∀ a, Valid (data a))
    (b : ℝ → A) (h : Continuous fun t => data (b t)) (t u : ℝ) :
    task (b t) = task (b u) := by
  obtain ⟨D,H⟩ := w
  have c : IsLocallyConstant (fun r => task (b r)) := by
    intro S
    rw [isOpen_iff_mem_nhds]
    intro r k
    have m := h.continuousAt.eventually ((open_majority D (task (b r))).eventually_mem
      (H (b r)))
    exact m.mono fun s p => by
      change task (b s) ∈ S
      rw [unique (g _) (H (b s)) p]
      exact k
  exact c.apply_eq_of_preconnectedSpace t u

end ClockNetwork.ClockTrials
