import SliceHorizonReversible

/-! # Time dependence of the actual detector exchange angle -/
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
variable {c d t u z ε e : ℝ}
variable {V : R}

def signal (c t : ℝ) (s : Menu c) :=
  let z := s.val.target c (conformal c (flat t))
  angle z.1 s.val.port z.2

def clockPair (hc : 0 < hubble c) (k : Spacelike V) (t : ℝ) (s : Menu c) :
    Pairing (signal c t s) :=
  pairing (final_space hc t s) k s.val.port (s.val.target c (conformal c (flat t))).2

theorem signal_formula (hc : 0 < hubble c) (t : ℝ) (s : Menu c) :
    signal c t s = -(phaseMean s.val (reduction c s.val * DeSitter.eta c t)/2) := by
  simp only [signal,flat_conformal,flat_target hc,angle,carrier_mean]
  ring

theorem law_signal (hc : 0 < hubble c) (t : ℝ) (s : Menu c) :
    law c t s = (1 - Real.sin (signal c t s))/2 := by
  rw [signal_formula hc,Real.sin_neg,sub_neg_eq_add,law,flat_conformal,flat_probability hc]
  rfl

theorem signal_small (hc : 0 < hubble c) (t : ℝ) (s : Menu c) :
    |signal c t s| < 1 := by
  rw [signal_formula hc,abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [phaseMean_small s.val (reduction c s.val * DeSitter.eta c t)]

theorem signal_close (hc : 0 < hubble c) (t : ℝ) (hu : 0 < u) (s : Menu c) :
    |signal c t s - signal c (t+u) s| ≤ lag c u / size c t := by
  rw [signal_formula hc,signal_formula hc,neg_sub_neg,← sub_div,abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hr := s.property.reduction_range hc
  have hw := phaseMean_close s.val (reduction c s.val * DeSitter.eta c (t+u))
    (reduction c s.val * DeSitter.eta c t)
  rw [← mul_sub,abs_mul,abs_of_pos hr.1,eta_lag hc,
    abs_of_pos (div_pos (lag_pos hc hu) (size_pos c t))] at hw
  linarith only [hw,mul_le_of_le_one_left (div_pos (lag_pos hc hu) (size_pos c t)).le hr.2]

theorem signal_visible (hc : 0 < hubble c) :
    ∃ s : Menu c, ∀ᶠ t in atTop, ∀ u > 0,
      2 * sensitivity * (lag c u / size c t) ≤ |signal c t s - signal c (t+u) s| := by
  obtain ⟨s,hs⟩ := law_separates hc
  refine ⟨s,?_⟩
  filter_upwards [hs] with t ht
  intro u hu
  have h := ht u hu
  rw [law_signal hc,law_signal hc] at h
  have hs := (abs_le.mp (sin_bound (signal c t s) (signal c (t+u) s))).2
  linarith only [hs,h]
#print axioms signal_formula
#print axioms law_signal
#print axioms signal_small
#print axioms signal_close
#print axioms signal_visible

end ADM.Slice.GraphFlux.ProperNormal.Horizon
