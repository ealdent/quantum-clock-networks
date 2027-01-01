import SliceHorizonLinear

/-! # One setting works at every sufficiently late time in the expanding chart -/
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
def sensitivity := avg lamp / 64

theorem sensitivity_pos : 0 < sensitivity := div_pos lamp_mean (by norm_num)

theorem fixed_setting (hc : 0 < hubble c) :
    ∃ s : Setting, Fits c s ∧ ∀ {z y : ℝ}, |z| ≤ 1/4 → |y| ≤ 1/4 → z ≤ y →
      sensitivity * (y-z) ≤ s.prob c (flat y) - s.prob c (flat z) := by
  have ht := amount_zero.const_mul (hubble c)
  rw [mul_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).exists
  change hubble c * amount n < 1/2 at hn
  have hm : 1/2 < shrink c (amount n) := by unfold shrink; linarith
  let s := unitProbe n
  have hp : 0 < shrink c (amount n) := by linarith
  have hf : Fits c s := ⟨hp,hp⟩
  have hb : 1/4 ≤ reduction c s := by
    change 1/4 ≤ shrink c (amount n) * shrink c (amount n)
    nlinarith
  obtain ⟨hr,hs⟩ := hf.reduction_range hc
  have he {t : ℝ} (h : |t| ≤ 1/4) : |reduction c s * t| ≤ 1/4 := by
    rw [abs_mul,abs_of_pos hr]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans h
  refine ⟨s,hf,?_⟩
  intro z y hz hy hle
  rw [flat_probability hc,flat_probability hc]
  refine le_trans ?_ (lamp_response n (he hz) (he hy) (mul_le_mul_of_nonneg_left hle hr.le))
  rw [← mul_sub,sensitivity]
  linarith only [mul_le_mul_of_nonneg_right hb
    (mul_nonneg lamp_mean.le (sub_nonneg.mpr hle))]
#print axioms sensitivity_pos
#print axioms fixed_setting

end ADM.Slice.GraphFlux.ProperNormal.Horizon
