import TorusShortReference

/-! # A single scale estimator using only the signed energy gap -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}

variable {ν v t : ℝ}

theorem lower (hn : ν ≠ 0) (hv : v ∈ Icc 0 (halfPeriod ν)) (ht : t ∈ Icc 0 (halfPeriod ν)) :
    2*sensitivity ν * |v-t| ≤ ‖reference ν v - reference ν t‖ := by
  have h1 : |fringe ν v - fringe ν t| ≤ ‖reference ν v - reference ν t‖ :=
    (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (reference ν v - reference ν t) false)
  have h2 : |second ν v - second ν t| ≤ ‖reference ν v - reference ν t‖ :=
    (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (reference ν v - reference ν t) true)
  linarith only [chord hn hv ht,h1,h2]

theorem fit (ν : ℝ) (y : Bool → ℝ) :
    ∃ t ∈ Icc 0 (halfPeriod ν), IsMinOn (fun v => ‖reference ν v-y‖) (Icc 0 (halfPeriod ν)) t := by
  have hc : Continuous (reference ν) := by
    apply continuous_pi
    rintro (_|_)
    · change Continuous (fringe ν); unfold fringe; fun_prop
    · change Continuous (second ν); unfold second; fun_prop
  exact isCompact_Icc.exists_isMinOn ⟨0,le_rfl,by unfold halfPeriod; positivity⟩
    (hc.sub continuous_const).norm.continuousOn

def estimate (ν : ℝ) (y : Bool → ℝ) := Classical.choose (fit ν y)

theorem estimate_error (hn : ν ≠ 0) (hv : v ∈ Icc 0 (halfPeriod ν)) (y : Bool → ℝ) :
    |estimate ν y - v| ≤ ‖y-reference ν v‖ / sensitivity ν := by
  have he := Classical.choose_spec (fit ν y)
  have ht : estimate ν y ∈ Icc 0 (halfPeriod ν) := he.1
  have hm : ‖reference ν (estimate ν y)-y‖ ≤ ‖reference ν v-y‖ := he.2 hv
  have hl := (lower hn ht hv).trans
    (norm_sub_le_norm_sub_add_norm_sub _ y _)
  rw [norm_sub_rev (reference ν v)] at hm
  rw [le_div_iff₀ (sensitivity_pos hn)]
  linarith

#print axioms lower
#print axioms estimate_error

end ADM.Quantum.TorusAtlas.Clip.Short
