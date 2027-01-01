import TorusCanonicalModeReadout
import TorusCanonicalProtocolTest

/-! # A nonzero calibration factor and a pair of binary settings -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open scoped Real Topology InnerProductSpace ComplexConjugate
open ADM.Slice (X)
open ADM.Slice.WaveSharp (Momentum angle phase phase_norm phase_neg phase_add)
open ADM.Slice.Tidal
open Smear (Profile)
open Scalar (omega)
open Fock (ground embed)
open Fock.Pulse (U U_norm U_zero U_deriv localUnitary localUnitary_shift)
open Apparatus (mean mean_eq)
open Measurement (epoch)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1300000
variable {δ δ' s c a radius ν : ℝ} {p : Profile δ} {b : Slot}

variable {q : Profile δ'} {d : Slot}
variable (F : Line q d ν)

def baseline (q : Profile δ') (d : Slot) (y : X) (l : ℝ) :=
  seedValue (pairKick q d y l 0)

theorem baseline_zero (q : Profile δ') (d : Slot) (y : X) : baseline q d y 0 = 1 := by
  simp only [baseline,seedValue,pairKick,localUnitary,neg_zero,U_zero,mul_one,
    ContinuousLinearMap.one_apply,inner_self_eq_norm_sq_to_K,Fock.ground_norm,map_one,one_pow]

theorem baseline_cont (q : Profile δ') (d : Slot) (y : X) :
    Continuous (baseline q d y) := by
  have hd : Continuous (fun l => localUnitary q d (-l) 0 y (embed ground)) :=
    (Fock.Pulse.localUnitary_joint q d).comp
      (f:=fun l : ℝ => (-l,0,y,embed ground)) (by fun_prop)
  have hv : Continuous (fun l => pairKick q d y l 0 (embed ground)) :=
    (Fock.Pulse.localUnitary_joint q d).comp
      (f:=fun l : ℝ => (l,0,0,localUnitary q d (-l) 0 y (embed ground))) (by fun_prop)
  exact (continuous_const (y:=embed ground)).inner (𝕜:=ℂ) hv

theorem baseline_near (q : Profile δ') (d : Slot) (y : X) :
    ∀ᶠ l in 𝓝[>] (0:ℝ), baseline q d y l ≠ 0 :=
  (baseline_cont q d y).continuousWithinAt.eventually
    (eventually_ne_nhds (by rw [baseline_zero]; exact one_ne_zero))

def fromPair (p q : ℝ) : ℂ := ((2*p-1:ℝ):ℂ) + ((2*q-1:ℝ):ℂ) * Complex.I

theorem pair_value (q : Profile δ') (d : Slot) (y : X) (l s c t : ℝ) (x : Fock.Space) :
    fromPair (prediction s c x (realMeter q d y l) t)
      (prediction s c x (meter q d y l) t) =
      ⟪Fock.flow (epoch s c t) x,pairKick q d y l 0 (Fock.flow (epoch s c t) x)⟫_ℂ := by
  let v := Fock.flow (epoch s c t) x
  have h := real_mean q d y l 0 v
  have k := meter_mean q d y l 0 v
  rw [Fock.flow_law.zero,ContinuousLinearMap.one_apply] at h k
  have he (r : ℝ) : 2 * (1/2 * (1+r))-1 = r := by ring
  rw [fromPair,prediction,prediction,responseAt,responseAt,he,he,h,k,Complex.re_add_im]

#print axioms baseline_zero
#print axioms baseline_cont
#print axioms baseline_near
#print axioms pair_value

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
