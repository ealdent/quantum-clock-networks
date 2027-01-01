import SliceHorizonLower

/-! # The exact conformal lag of two prescribed proper readings -/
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
def lag (c u : ℝ) := (1 - Real.exp (-(hubble c * u))) / hubble c

theorem eta_neg (hc : 0 < hubble c) (t : ℝ) : DeSitter.eta c t < 0 := by
  rw [DeSitter.eta,if_neg hc.ne']
  exact div_neg_of_neg_of_pos (by norm_num) (mul_pos hc (size_pos c t))

theorem lag_pos (hc : 0 < hubble c) (hu : 0 < u) : 0 < lag c u :=
  div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hc hu)))) hc

theorem eta_lag (hc : 0 < hubble c) (t u : ℝ) :
    DeSitter.eta c (t+u) - DeSitter.eta c t = lag c u / size c t := by
  simp only [DeSitter.eta,if_neg hc.ne',size,lag,mul_add,Real.exp_add,Real.exp_neg]
  field_simp
  ring

theorem small_late (hc : 0 < hubble c) :
    ∀ᶠ t in atTop, |DeSitter.eta c t| ≤ 1/4 := by
  have hh : Tendsto (size c) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)
  have hb : Tendsto (fun t => (-1:ℝ)/(hubble c * size c t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hh.const_mul_atTop hc)
  have he : Tendsto (DeSitter.eta c) atTop (𝓝 0) := by
    unfold DeSitter.eta
    simpa only [if_neg hc.ne'] using hb
  exact he.abs.eventually (ge_mem_nhds (by norm_num))
#print axioms eta_neg
#print axioms lag_pos
#print axioms eta_lag
#print axioms small_late

end ADM.Slice.GraphFlux.ProperNormal.Horizon
