import SliceHorizonFit

/-! # Flat-slice probability as a function of final conformal time -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal.Horizon
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
open HJ.Flow
open Tidal.Fock (Space ground embed ground_norm)
variable {c d t u z y ε e : ℝ}
variable {s : Setting}

def phaseMean (s : Setting) (z : ℝ) :=
  let m := band s.bandBit
  avg (C (flat z) (freq m.val.1) m.val.1 (offset s.phaseBit) * mask s.atMark s.width)

def response (s : Setting) (z : ℝ) := (1+Real.sin (phaseMean s z / 2))/2

theorem carrier_mean (s : Setting) (z : ℝ) :
    avg (dot (carrier (band s.bandBit) (mask s.atMark s.width)) (wave (flat z) s.port)) =
      4 * phaseMean s z :=
  (reading_eq (flat_space z) (flat_space z) ground_norm s.port _).symm.trans
    (carrier_read (flat_space z) (flat_space z) ground_norm
      (band s.bandBit) s.phaseBit (mask s.atMark s.width))

theorem phaseMean_small (s : Setting) (z : ℝ) : |phaseMean s z| < 2 := by
  have he := base_small (flat_space z) (flat_space z) ground_norm s.port s.atMark s.width
  rw [reading_eq (flat_space z) (flat_space z) ground_norm,show s.port.1 = band s.bandBit from rfl,
    carrier_mean,abs_mul] at he
  norm_num at he
  linarith

theorem Fits.works (hs : Fits c s) (hc : 0 < hubble c) (hz : z < 0) :
    s.Works c (flat z) := by
  refine ⟨(fits_iff hc hz s).mp hs,?_⟩
  rw [flat_target hc]
  simp only [carrier_mean,abs_mul]
  norm_num
  linarith [phaseMean_small s (reduction c s * z)]

theorem flat_probability (hc : 0 < hubble c) (s : Setting) (z : ℝ) :
    s.prob c (flat z) = response s (reduction c s * z) := by
  rw [Setting.prob,flat_target hc]
  simp only [response,carrier_mean]
  congr 3
  ring
#print axioms carrier_mean
#print axioms phaseMean_small
#print axioms Fits.works
#print axioms flat_probability

end ADM.Slice.GraphFlux.ProperNormal.Horizon
