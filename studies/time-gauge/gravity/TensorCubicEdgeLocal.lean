import TensorCubicEdgeMinimal

/-! # The correction depends exactly on the three endpoint derivatives -/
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

variable {p : ℝ → ℂ}

def jet (f : ℝ → ℂ) (r : ℝ) := (f r,deriv f r,deriv (deriv f) r)

theorem jet_zero : jet f r = 0 ↔ clean f r := by
  simp [jet,clean,Prod.ext_iff]

theorem jet_germ (h : f =ᶠ[𝓝 r] p) : jet f r = jet p r :=
  congrArg₂ Prod.mk h.eq_of_nhds (congrArg₂ Prod.mk h.deriv.eq_of_nhds h.deriv.deriv.eq_of_nhds)

theorem sub_deriv (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p) :
    deriv (f-p) = deriv f - deriv p :=
  funext fun x => deriv_sub ((contDiff_infty_iff_deriv.mp hf).1 x)
    ((contDiff_infty_iff_deriv.mp hp).1 x)

theorem jet_sub (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p) (r : ℝ) :
    jet (f-p) r = jet f r - jet p r := by
  unfold jet
  rw [sub_deriv hf hp,sub_deriv (contDiff_infty_iff_deriv.mp hf).2
    (contDiff_infty_iff_deriv.mp hp).2]
  rfl

theorem D_sub (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p) (c : ℝ) :
    Scan.D c (f-p) = Scan.D c f - Scan.D c p := by
  have hg : ContDiff ℝ ∞ (factor c) := (size_smooth c).mul contDiff_const
  rw [D_eq (f:=f-p) (hf.sub hp),D_eq hf,D_eq hp,sub_mul,sub_deriv (f:=f * factor c) (p:=p * factor c) (hf.mul hg) (hp.mul hg)]

theorem channel_sub (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p) (hc : c ≠ 0) (n j : ℕ) :
    channel c (f-p) n j = channel c f n j - channel c p n j := by
  induction n with
  | zero =>
    simp only [channel,Function.iterate_zero_apply,split,sub_mul]
  | succ n ih =>
    have e (b : ℝ → ℂ) : channel c b (n+1) j = Scan.D c (channel c b n j) :=
      Function.iterate_succ_apply' _ _ _
    rw [e,e,e,ih,D_sub (channel_smooth hf hc _ _) (channel_smooth hp hc _ _)]

theorem height_sub (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p) (hc : c ≠ 0) (n j : ℕ) (r : ℝ) :
    height c (f-p) n j r = height c f n j r - height c p n j r := by
  simp only [height,edge,Window.raise,channel_sub hf hp hc,Pi.sub_apply,sub_mul,mul_sub]

theorem height_same (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p) (hc : c ≠ 0)
    (h : jet f r = jet p r) {n : ℕ} (hn : n < 3) (j : ℕ) :
    height c f n j r = height c p n j r := by
  have he := (jet_zero.mp ((jet_sub hf hp r).trans (sub_eq_zero.mpr h)))
  rw [← sub_eq_zero,← height_sub hf hp hc]
  exact height_zero (silent_three.mpr he) (hf.sub hp) hc hn j

#print axioms jet_sub
#print axioms height_sub
#print axioms height_same

end Edge

end Window

end ADM.Quantum.HJ.TensorCubic
