import GowdyOrbitPack
import GowdyOrbitGauge

/-! # Testing for a common rotation across many modes -/
noncomputable section
namespace ADM.Gowdy.OrbitRead
open Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Gowdy.UV Gowdy.ArealLabel Gowdy.OrbitPack
open Real (cos sin)
open scoped ContDiff InnerProductSpace
variable {X Y X' Y' : ℕ → ℝ} {u v : ℝ → ℝ} {s : ℝ}

open OrbitGauge (Matches)
variable {S T : Finset ℕ}

theorem dist_mono (h : S ⊆ T) (X Y X' Y' : ℕ → ℝ) (θ : ℝ) :
    distanceSq S X Y X' Y' θ ≤ distanceSq T X Y X' Y' θ :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem dist_period (S : Finset ℕ) (X Y X' Y' : ℕ → ℝ) :
    Function.Periodic (distanceSq S X Y X' Y') (2 * Real.pi) := by
  intro θ
  unfold distanceSq
  apply sum_congr rfl
  intro i _
  have hf : freq i = (↑(i+1:ℕ):ℝ) := by simp [freq]
  rw [mul_add,hf,Real.cos_periodic.nat_mul (i+1),Real.sin_periodic.nat_mul (i+1)]

theorem dist_zero (S : Finset ℕ) (X Y X' Y' : ℕ → ℝ) (θ : ℝ) :
    distanceSq S X Y X' Y' θ = 0 ↔ Matches S X' Y' X Y θ := by
  rw [distanceSq,sum_eq_zero_iff_of_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))]
  unfold Matches
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),sq_eq_zero_iff,sq_eq_zero_iff,
    sub_eq_zero,sub_eq_zero]

def Related (X Y X' Y' : ℕ → ℝ) :=
  ∃ θ, ∀ S, Matches S X' Y' X Y θ

theorem detect (h : ¬ Related X Y X' Y') (θ : ℝ) :
    ∃ S, 0 < distanceSq S X Y X' Y' θ := by
  by_contra! hn
  exact h ⟨θ, fun S => (dist_zero _ _ _ _ _ _).mp (le_antisymm (hn S)
    (sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))⟩

#print axioms dist_mono
#print axioms dist_period
#print axioms dist_zero
#print axioms detect

end ADM.Gowdy.OrbitRead
