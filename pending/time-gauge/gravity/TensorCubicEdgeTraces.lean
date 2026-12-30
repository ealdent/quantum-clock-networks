import TensorCubicEdgeJets

/-! # The first nonsilent derivative controls the leading endpoint height -/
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

variable {n : ℕ}

def channel (c : ℝ) (f : ℝ → ℂ) (n j : ℕ) :=
  (Scan.D c)^[n] (stencil c j f)

def height (c : ℝ) (f : ℝ → ℂ) (n j : ℕ) := edge c (channel c f n j)

def carrier (c : ℝ) (j : ℕ) (r : ℝ) := (size c r:ℂ) * path c r ^ j

theorem split (c : ℝ) (j : ℕ) (f : ℝ → ℂ) : stencil c j f = f * carrier c j := by
  funext r
  simp only [stencil,Window.raise,carrier,Pi.mul_apply,mul_assoc]

theorem carrier_smooth (hc : c ≠ 0) (j : ℕ) : ContDiff ℝ ∞ (carrier c j) :=
  (size_smooth c).mul ((path_smooth hc).pow j)

theorem channel_smooth (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) (n j : ℕ) :
    ContDiff ℝ ∞ (channel c f n j) := by
  induction n with
  | zero =>
    rw [channel,Function.iterate_zero_apply,split]
    exact hf.mul (carrier_smooth hc j)
  | succ n ih =>
    rw [channel,Function.iterate_succ_apply']
    exact D_smooth ih _

theorem height_eq (h : Silent f r n) (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) (j : ℕ) :
    height c f n j r = -Complex.I *
      ((iteratedDeriv n f r * carrier c j r * (factor c r)^n) * size c r) := by
  have hg := carrier_smooth hc j
  unfold height edge Window.raise channel
  rw [split,(h.mul hf hg).leading (hf.mul hg),h.mul_at hf hg]

theorem height_ne (h : Silent f r n) (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) (j : ℕ) :
    height c f n j r ≠ 0 ↔ iteratedDeriv n f r ≠ 0 := by
  have ha := Complex.ofReal_ne_zero.mpr (size_pos c r).ne'
  have hp : path c r ≠ 0 := div_ne_zero Complex.I_ne_zero (mul_ne_zero (rate_ne hc) ha)
  have hb : carrier c j r ≠ 0 := mul_ne_zero ha (pow_ne_zero _ hp)
  have hg : factor c r ≠ 0 := mul_ne_zero ha Complex.I_ne_zero
  rw [height_eq h hf hc]
  simp only [ne_eq,mul_eq_zero,neg_eq_zero,Complex.I_ne_zero,hb,ha,pow_ne_zero n hg,or_false,
    false_or]

theorem height_zero (h : Silent f r n) (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) {m : ℕ}
    (hm : m < n) (j : ℕ) : height c f m j r = 0 := by
  rw [height_eq (h.less hm.le) hf hc,h _ hm,zero_mul,zero_mul,zero_mul,mul_zero]

#print axioms channel_smooth
#print axioms height_eq
#print axioms height_ne
#print axioms height_zero

end Edge

end Window

end ADM.Quantum.HJ.TensorCubic
