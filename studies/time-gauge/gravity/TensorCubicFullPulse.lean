import TensorCubicRateWindow

/-! # The three-mode transition depends only on the complete pulse and the expansion rate -/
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

namespace Readout
open Binary
open scoped ComplexConjugate

namespace Scale
variable {d u v : ℝ} {p : ℝ → ℂ}

theorem History.total (h : History s t f) (a b : ℝ) (ha : a ≤ s) (hb : t ≤ b)
    (hc : c ≠ 0) (e : Catalog) (g : Triad) :
    transition s t c f g = ∫ r in a..b, f r * sourceRate g e c r := by
  rw [← h.same ha hc e,← integrated_source (h.pad ha) hc g e]
  have z : (∫ r in t..b, f r * sourceRate g e c r) = 0 := by
    rw [← intervalIntegral.integral_zero (a:=t) (b:=b) (E:=ℂ)]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hb] at hr
    dsimp only
    rw [h.after r hr.1,zero_mul]
  have F := h.regular.continuous.mul (rate_continuous e g hc)
  rw [← intervalIntegral.integral_add_adjacent_intervals (F.intervalIntegrable a t)
    (F.intervalIntegrable t b),z,add_zero]

theorem History.independent (h : History s t f) (k : History u v f)
    (hc : c ≠ 0) (e : Catalog) (g : Triad) :
    transition s t c f g = transition u v c f g := by
  rw [h.total (min s u) (max t v) (min_le_left _ _) (le_max_left _ _) hc e,
    k.total (min s u) (max t v) (min_le_right _ _) (le_max_right _ _) hc e]

theorem Map.full (L : Map c d) (hc : c ≠ 0) (hd : d ≠ 0)
    (e : Catalog) (g : Triad) {n : ℕ} (hn : 2 ≤ n) (h : History s t (schedule d n c)) :
    transition s t c (schedule d n c) g = (L.a:ℂ) * transition (-1) 1 d (shape n) g := by
  rw [h.independent (L.runs hd hn) hc e]
  have h₀ : Bump (L.atTime (L.inverse (-1))) (L.atTime (L.inverse 1)) (shape n) := by
    rw [L.right_inv,L.right_inv]
    exact (tone_history hn).toBump
  have eq := L.transfer hc hd e h₀ g
  rw [L.right_inv,L.right_inv] at eq
  rw [← eq,← integrated_source (L.runs hd hn).toBump hc g e,
    ← integrated_source (L.pull_bump h₀) hc g e,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [L.schedule_eq hd,pull]
  have hnz : (L.a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.positive.ne'
  field_simp

#print axioms History.independent
#print axioms Map.full

end Scale

end Readout

end Window

end ADM.Quantum.HJ.TensorCubic
