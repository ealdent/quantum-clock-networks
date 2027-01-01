import TensorCubicMix

/-! # The tensor cubic preserves the tail of the time moments -/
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

namespace Scan

def factor (n : ℕ) : ℂ := (1-(n:ℂ)) * (5*(n:ℂ)^2-57*n+144) / 144

theorem factor_ne {n : ℕ} (hn : 8 ≤ n) : factor n ≠ 0 := by
  have h : 8 ≤ (n:ℝ) := by exact_mod_cast hn
  have ha : 1 - (n:ℝ) ≠ 0 := by linarith
  have hb : 5*(n:ℝ)^2-57*n+144 ≠ 0 := by
    have e : 0 < 5*((n:ℝ)-8)^2 + 23*(n-8:ℝ)+8 := by nlinarith [sq_nonneg ((n:ℝ)-8)]
    linarith
  have e := Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero ha hb) (by norm_num : (144:ℝ) ≠ 0))
  push_cast at e
  exact e

theorem stencil_J (hc : c ≠ 0) (s t : ℝ) (f : ℝ → ℂ) (n j : ℕ) :
    J s t c (stencil c j f) n =
      (-Complex.I)^j * J s t c (Window.raise c f) (n+j) := by
  rw [J,J,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  have hp : path c r = -Complex.I * eta c r := by
    have e := conformal hc 1 r
    push_cast at e
    linear_combination e
  dsimp only [stencil]
  rw [hp,mul_pow,pow_add]
  ring

theorem effective_J (h : Bump s t f) (hc : c ≠ 0) (n : ℕ) :
    J s t c (effective c f) (n+3) = factor (n+3) * J s t c (Window.raise c f) (n+3) := by
  have hv : Continuous (fun x => (eta c x:ℂ)) := Complex.continuous_ofReal.comp (eta_cont _)
  rw [J,fold h hc (hv.pow (n+3))]
  change combine (J s t c _ _) (J s t c _ _) (J s t c _ _) (J s t c _ _) = _
  rw [D_J (h.stencil hc 1) c (n+2),D_J (D_bump (h.stencil hc 2) c) c (n+2),
    D_J (h.stencil hc 2) c (n+1),D_J (D_bump (D_bump (h.stencil hc 3) c) c) c (n+2),
    D_J (D_bump (h.stencil hc 3) c) c (n+1),D_J (h.stencil hc 3) c n]
  simp only [stencil_J hc,Nat.add_zero,Nat.add_assoc,show 2+1=3 from rfl]
  unfold combine factor
  push_cast
  rw [show (-Complex.I)^3 = Complex.I by rw [pow_succ,neg_sq,Complex.I_sq]; ring,
    neg_sq,Complex.I_sq]
  ring_nf
  simp only [Complex.I_sq,show Complex.I^4=1 by rw [show 4=2*2 from rfl,pow_mul,Complex.I_sq]; norm_num]
  ring

#print axioms factor_ne
#print axioms stencil_J
#print axioms effective_J

end Scan

end Window

end ADM.Quantum.HJ.TensorCubic
