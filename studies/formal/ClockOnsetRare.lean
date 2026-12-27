import Formal.ClockOnsetPostselection

/-!
With a bounded number of modes a persistent later conditional difference forces the less likely selection event to become rare. The identity of that event can alternate.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open Filter Topology
variable {x y : ℝ}
variable {p q r s : ℕ → ℝ → ℝ} {Λ Δ : ℕ → Finset ℝ}

theorem vanishing_selection (k : Quiet (differenceRatio p r q s) x y) (g : x < y)
    (l : ∀ t ∈ Set.Icc x y, ∀ᶠ n in atTop,
      r n t ∈ Set.Ioc (0:ℝ) 1 ∧ s n t ∈ Set.Ioc (0:ℝ) 1)
    (a : ∀ n, Limited (Λ n) (p n) ∧ Limited (Λ n) (r n))
    (b : ∀ n, Limited (Δ n) (q n) ∧ Limited (Δ n) (s n))
    (K : ℕ) (u : ∀ n, (Λ n).card * (Δ n).card ≤ K)
    (t : ℝ) {δ : ℝ} (d : 0 < δ)
    (z : ∀ᶠ n in atTop, 0 < r n t ∧ 0 < s n t ∧ δ ≤ |differenceRatio p r q s n t|) :
    Tendsto (fun n => min (r n t) (s n t)) atTop (𝓝 0) := by
  have m (n) : Limited (plusSet (Λ n) (Δ n)) (jointDifference p r q s n) :=
    cross (a n).1 (a n).2 (b n).1 (b n).2
  have v := (joint_quiet k l).bounded g m K
    (fun n => (size (Λ n) (Δ n)).trans (u n)) t
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [z,Metric.tendsto_nhds.mp v (δ*ε*ε) (by positivity)] with n t' w
  obtain ⟨r',s',c⟩ := t'
  rw [Real.dist_eq,sub_zero,abs_of_pos (lt_min r' s')]
  rw [Real.dist_eq,sub_zero,jointDifference,cross_identity r'.ne' s'.ne',
    abs_of_pos r',abs_of_pos s'] at w
  by_contra! h
  exact (not_le_of_gt w) (mul_le_mul
    (mul_le_mul c (h.trans (min_le_left _ _)) e.le (abs_nonneg _))
    (h.trans (min_le_right _ _)) e.le (mul_nonneg (abs_nonneg _) r'.le))

end ClockNetwork.Onset
