import TensorCubicEdgeUpper
import EinsteinPhase

/-! # On comparable triangles only the cubic stencil survives at the leading boundary order -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
open scoped ContDiff
variable {s t : ℝ} {f : ℝ → ℂ}

namespace Edge
open Scan
variable {r : ℝ}

structure Comparable (T : Triple) : Prop where
  unit : Unit T
  x : T.sum / 10 ≤ T.x
  y : T.sum / 10 ≤ T.y
  z : T.sum / 10 ≤ T.z

variable {T : Triple}

theorem Comparable.cube (h : Comparable T) : T.sum^3 ≤ 1000 * T.prod := by
  have ht := T.positive
  have he : T.sum / 10 * (T.sum / 10) * (T.sum / 10) ≤ T.x * T.y * T.z :=
    mul_le_mul (mul_le_mul h.x h.y (by positivity) T.hx.le) h.z
      (by positivity) (mul_pos T.hx T.hy).le
  unfold Triple.prod
  linarith only [he]

def measure (v : ℕ → ℂ) := ‖v 0‖ + ‖v 1‖ + ‖v 2‖

theorem measure_nonneg (v : ℕ → ℂ) : 0 ≤ measure v := by unfold measure; positivity

theorem loss_bound (h : Comparable T) (v : ℕ → ℂ) :
    ‖weighted T v - (T.prod:ℂ) * v 3‖ * T.sum ≤ (1000 * measure v) * T.prod := by
  have hs := h.unit.sum
  have ht := T.positive
  have hb := pairs_bound T
  rw [weighted,add_sub_cancel_right]
  have h₀ : 1 ≤ T.sum^2 := one_le_pow₀ hs
  have h₁ : T.sum ≤ T.sum^2 := le_self_pow₀ hs (by decide)
  have he : ‖v 0 + T.sum * v 1 + T.pairs * v 2‖ ≤ T.sum^2 * measure v := by
    apply le_trans ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,measure,mul_add]
    exact add_le_add (add_le_add (le_mul_of_one_le_left (norm_nonneg _) h₀)
      (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)))
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  calc
    _ ≤ T.sum^2 * measure v * T.sum := mul_le_mul_of_nonneg_right he ht.le
    _ = T.sum^3 * measure v := by ring
    _ ≤ (1000 * T.prod) * measure v :=
      mul_le_mul_of_nonneg_right h.cube (measure_nonneg _)
    _ = _ := by ring

def top (c : ℝ) (f : ℝ → ℂ) (n : ℕ) (T : Triple) (r : ℝ) :=
  height c f n 3 r * oscillation c T.sum r

def expense (c : ℝ) (f : ℝ → ℂ) (n : ℕ) (r : ℝ) :=
  1000 * measure (fun j => height c f n j r)

theorem expense_nonneg (c : ℝ) (f : ℝ → ℂ) (n : ℕ) (r : ℝ) :
    0 ≤ expense c f n r := mul_nonneg (by norm_num) (measure_nonneg _)

theorem expense_bound (h : Comparable T) (c : ℝ) (f : ℝ → ℂ) (n : ℕ) (r : ℝ) :
    ‖boundary c f n T r - T.prod * top c f n T r‖ * T.sum ≤ expense c f n r * T.prod := by
  rw [boundary,top,← mul_assoc,← sub_mul,norm_mul,oscillation_norm,mul_one]
  exact loss_bound h _

#print axioms Comparable.cube
#print axioms loss_bound
#print axioms expense_bound

end Edge

end Window

end ADM.Quantum.HJ.TensorCubic
