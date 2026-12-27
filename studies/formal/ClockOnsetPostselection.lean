import Formal.ClockOnsetLimits

/-!
A conditional signal can evade the finite-mode obstruction by a vanishing selection probability. Otherwise its cross product also needs unbounded support.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open Filter Topology
variable {x y : ℝ}
variable {p q r s : ℕ → ℝ → ℝ} {Λ Δ : ℕ → Finset ℝ}

def differenceRatio (p r q s : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) :=
  p n t / r n t - q n t / s n t

def jointDifference (p r q s : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) :=
  p n t * s n t - r n t * q n t

theorem joint_quiet (k : Quiet (differenceRatio p r q s) x y)
    (l : ∀ t ∈ Set.Icc x y, ∀ᶠ n in atTop,
      r n t ∈ Set.Ioc (0:ℝ) 1 ∧ s n t ∈ Set.Ioc (0:ℝ) 1) :
    Quiet (jointDifference p r q s) x y := by
  intro t u
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [l t u,Metric.tendsto_nhds.mp (k t u) ε e] with n v w
  rw [Real.dist_eq,sub_zero] at w ⊢
  exact (mass_bound (p:=p n) (q:=q n) v.1 v.2 (le_refl _)).trans_lt w

theorem conditional_growth (k : Quiet (differenceRatio p r q s) x y) (g : x < y)
    (l : ∀ t ∈ Set.Icc x y, ∀ᶠ n in atTop,
      r n t ∈ Set.Ioc (0:ℝ) 1 ∧ s n t ∈ Set.Ioc (0:ℝ) 1)
    (a : ∀ n, Limited (Λ n) (p n) ∧ Limited (Λ n) (r n))
    (b : ∀ n, Limited (Δ n) (q n) ∧ Limited (Δ n) (s n))
    (t : ℝ) {δ η : ℝ} (d : 0 < δ) (e : 0 < η)
    (z : ∀ᶠ n in atTop, η ≤ r n t ∧ η ≤ s n t ∧ δ ≤ |differenceRatio p r q s n t|) :
    Tendsto (fun n => (Λ n).card * (Δ n).card) atTop atTop := by
  have m (n) : Limited (plusSet (Λ n) (Δ n)) (jointDifference p r q s n) :=
    cross (a n).1 (a n).2 (b n).1 (b n).2
  have o : ∀ᶠ n in atTop, δ*η*η ≤ |jointDifference p r q s n t| := by
    filter_upwards [z] with n v
    obtain ⟨u,w,c⟩ := v
    rw [jointDifference,cross_identity (e.trans_le u).ne' (e.trans_le w).ne',
      abs_of_pos (e.trans_le u),abs_of_pos (e.trans_le w)]
    exact mul_le_mul (mul_le_mul c u e.le (abs_nonneg _)) w e.le
      (mul_nonneg (abs_nonneg _) (e.trans_le u).le)
  exact tendsto_atTop_mono (fun n => size (Λ n) (Δ n))
    ((joint_quiet k l).growth g m t (by positivity) o)

end ClockNetwork.Onset
