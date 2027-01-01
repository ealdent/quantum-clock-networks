import TensorCubicTrialPulse

/-! # Preparing a reference from the free binary rate instead of a proper-time trigger -/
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

def control (d : ℝ) (n : ℕ) (R : ℝ) :=
  shape n (Real.log (R / hubble d) / hubble d)

def schedule (d : ℝ) (n : ℕ) (c r : ℝ) := control d n (DeSitter.rate c r)

theorem rate_trigger (d : ℝ) (n : ℕ) (e : Catalog) (c r : ℝ) :
    schedule d n c r = control d n (Torus.probeRate e (Torus.state e c r) 0) := by
  rw [Torus.signed_rate]
  rfl

theorem readTime (hd : d ≠ 0) (r : ℝ) :
    Real.log (DeSitter.rate d r / hubble d) / hubble d = r := by
  have hh := Complex.ofReal_ne_zero.mp (rate_ne hd)
  rw [DeSitter.rate,mul_div_cancel_left₀ _ hh,size,Real.log_exp,mul_div_cancel_left₀ _ hh]

theorem reference (e : Catalog) (hd : d ≠ 0) (g : Triad) (hv : V g ≠ 0) :
    ∃ n : ℕ, 2 ≤ n ∧ transition (-1) 1 d (shape n) g ≠ 0 := by
  have h : sourceRate g e d 0 ≠ 0 := by
    have a := Scan.nonzero hd g hv
    rw [sourceRate_eq e g hd]
    rw [show Complex.I * size d 0 * V g * (multiplier d (frequencies g) *
        product (frequencies g) d 0) = Complex.I * V g * multiplier d (frequencies g) *
          product (frequencies g) d 0 by simp [size,mul_assoc]]
    exact mul_ne_zero a (product_ne _ _ _)
  obtain ⟨n,hn,he⟩ := tone_pos (rate_continuous e g hd) h
  exact ⟨n,hn,by rw [← integrated_source (tone_history hn).toBump hd g e]; exact he⟩

def shift (c d : ℝ) := Real.log (c/d)/hubble d

def dial (hd : d ≠ 0) (hc : 0 < c/d) : Map c d where
  a := c/d
  b := shift c d
  positive := hc
  rate := by unfold hubble; field_simp
  initial := by
    have hh := Complex.ofReal_ne_zero.mp (rate_ne hd)
    rw [size,shift,mul_div_cancel₀ _ hh,Real.exp_log hc]

namespace Map

variable (L : Map c d)

theorem schedule_eq (hd : d ≠ 0) (n : ℕ) :
    schedule d n c = fun r => shape n (L.atTime r) := by
  funext r
  rw [schedule,control,← L.equal_rate r,readTime hd]

theorem composed (h : History u v p) :
    History (L.inverse u) (L.inverse v) (fun r => p (L.atTime r)) := by
  have hm (r : ℝ) : Tendsto L.atTime (𝓝 (L.inverse r)) (𝓝 r) :=
    by simpa only [L.right_inv] using (L.smooth.continuous.continuousAt (x:=L.inverse r)).tendsto
  refine ⟨⟨h.regular.comp L.smooth,(hm _).eventually h.left,(hm _).eventually h.right⟩,?_,?_,?_⟩
  · intro r hr
    exact h.before _ ((L.strict.monotone hr).trans_eq (L.right_inv u))
  · intro r hr
    exact h.after _ ((L.right_inv v).symm.trans_le (L.strict.monotone hr))
  · apply L.strict.lt_iff_lt.mp
    rw [L.right_inv,L.right_inv]
    exact h.duration

theorem runs (hd : d ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    History (L.inverse (-1)) (L.inverse 1) (schedule d n c) := by
  rw [L.schedule_eq hd]
  exact L.composed (tone_history hn)

end Map

#print axioms reference
#print axioms rate_trigger
#print axioms Map.runs

end Scale

end Readout

end Window

end ADM.Quantum.HJ.TensorCubic
