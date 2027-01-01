import TensorCubicFullPulse

/-! # One nonzero triangle calibrates the physical tensor clock on a chosen branch -/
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

def calibration (d : ℝ) (n : ℕ) (g : Triad) :=
  transition (-1) 1 d (shape n) g

def estimate (e : Catalog) (d : ℝ) (n : ℕ) (g : Triad) (Y : ℝ → fixed e) :=
  d * (record e Y g / calibration d n g).re

def properTime (e : Catalog) (d : ℝ) (n : ℕ) (g : Triad) (Y : ℝ → fixed e) :=
  Torus.probeTime e (estimate e d n g Y) (Y 0) 0

theorem decode (e : Catalog) (hd : d ≠ 0) (hc : 0 < c/d)
    (g : Triad) {n : ℕ} (hn : 2 ≤ n) (hnz : calibration d n g ≠ 0)
    (h : History s t (schedule d n c)) {Y : ℝ → fixed e} (hy : Trials e s t c (schedule d n c) Y) :
    estimate e d n g Y = c ∧ properTime e d n g Y = t := by
  have h0 : c ≠ 0 := by intro he; simp [he] at hc
  have eq : record e Y g = ((c/d:ℝ):ℂ) * calibration d n g := by
    rw [hy.read h0]
    exact (dial hd hc).full h0 hd e g hn h
  have q : estimate e d n g Y = c := by
    rw [estimate,eq,mul_div_cancel_right₀ _ hnz,Complex.ofReal_re,mul_div_cancel₀ _ hd]
  exact ⟨q,by rw [properTime,q,hy.start,Torus.time_from_probe e c t 0 h0]⟩

/-- Select a pulse once using the reference model. On every background
on this sign branch a run exists, and any complete run gives the clock. -/
theorem one_channel (e : Catalog) (hd : d ≠ 0) (g : Triad) (hv : V g ≠ 0) :
    ∃ n : ℕ, 2 ≤ n ∧ calibration d n g ≠ 0 ∧ ∀ c : ℝ, 0 < c/d →
      (∃ s t, History s t (schedule d n c) ∧
        Trials e s t c (schedule d n c) (model e s t c (schedule d n c))) ∧
      ∀ s t, History s t (schedule d n c) → ∀ Y : ℝ → fixed e,
        Trials e s t c (schedule d n c) Y →
        estimate e d n g Y = c ∧ properTime e d n g Y = t := by
  obtain ⟨n,hn,hnz⟩ := reference e hd g hv
  refine ⟨n,hn,hnz,fun c hc => ⟨?_,fun _ _ h _ hy => decode e hd hc g hn hnz h hy⟩⟩
  have h0 : c ≠ 0 := by intro he; simp [he] at hc
  have q := (dial hd hc).runs hd hn
  exact ⟨_,_,q,model_trials e q.toBump h0⟩

theorem fundamental : V (family 0) ≠ 0 := by
  intro he
  have h := family_cost 0
  simp [he] at h
  exact lower_pos.not_ge h

#print axioms decode
#print axioms one_channel
#print axioms fundamental

end Scale

end Readout

end Window

end ADM.Quantum.HJ.TensorCubic
