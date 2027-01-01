import SplitLongLimit
import SplitLongNoise

/-! # Loss of uniform control on the same exact homogeneous data -/
noncomputable section
namespace ADM.Split.AxialLie
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
open Dispersion (Axial Nonalias cosMode sinMode cosProfile)
open NodeShift (spatial DS)
open Three.BetaTest (movedSite)
variable {n : ℕ} {z : Raw n} {u v : R}

open AxialData
variable {k : ℤ} {a b : Cell n → ℝ} {p t : ℝ}

def ground (n : ℕ) := @data n 1 0 0 1

theorem ground_tests (n : ℕ) (d : ℝ) :
    vacuumTests (ground n) d ∧ ∀ X, clock (ground n) X = -1 := by
  rw [vacuum_iff]
  refine ⟨onGrid one_ne_zero (fun _ _ _ => rfl) (fun _ _ _ => rfl) _,fun X => ?_⟩
  rw [clock,ground,(meanArea_clock _ _ _ _ _).2,mul_one]

theorem fixed_divided (d : ℕ → ℝ) (hd : ∀ j, d j ≠ 0) (k : ℤ) (δ : ℝ) :
    Tendsto (fun j => divided (ground (cut j)) (d j) k δ) atTop (𝓝 0) := by
  simp only [ground,divided_data (hd _),one_mul]
  simpa using Complex.continuous_ofReal.continuousAt.tendsto.comp ((fixed_limit k).comp cut_top)

theorem fast_divided (d : ℕ → ℝ) (hd : ∀ j, d j ≠ 0) (δ : ℝ) :
    Tendsto (fun j => (divided (ground (cut j)) (d j) (fast j) δ).re) atTop atTop := by
  simp only [ground,divided_data (hd _),one_mul,Complex.ofReal_re]
  exact fast_limit

def joint (z : Raw n) (d : ℝ) (k : ℤ) (δ : ℝ) :=
  2 * noise z d (spatial (cosineShift k δ)) * noise z d (spatial (sineShift k δ))

theorem residual_growth (z : ∀ j, Raw (cut j)) (hz : ∀ j, Flat (z j))
    (d : ℕ → ℝ) (hd : ∀ j, d j ≠ 0) (X : ∀ _ : ℕ, Vec R) (δ : ℕ → ℝ) {c : ℝ}
    (hc : 0 < c) (hr : ∀ᶠ j in atTop, c ≤ (d j)^2 * |clock (z j) (X j)|) :
    Tendsto (fun j => joint (z j) (d j) (fast j) (δ j)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (Tendsto.pos_mul_atTop hc tendsto_const_nhds fast_limit)
  filter_upwards [hr] with j hj
  calc
    c * factor (cut j) (fast j) ≤ c * |factor (cut j) (fast j)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hc.le
    _ ≤ _ := (mul_le_mul_of_nonneg_right hj (abs_nonneg _)).trans
      (noise_clock (hz j) (hd j) (X j) _ _)

#print axioms ground_tests
#print axioms fixed_divided
#print axioms fast_divided
#print axioms residual_growth

end ADM.Split.AxialLie
