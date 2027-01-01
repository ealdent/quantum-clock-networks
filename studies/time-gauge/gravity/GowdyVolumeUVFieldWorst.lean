import GowdyVolumeUVFieldSeparate

/-! # The worst-case risk can approach one even on a two-point area range -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Field
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
variable {b L U : ℝ}


open VolumeUVDirect (constLift constLift_ae constLift_mean)
variable {x y : State} {N n : ℕ}

theorem risk_sum {ε : ℝ} (hsep : 2*ε ≤ |a-b|) (N : ℕ) (hx : ‖x‖ = 1) :
    1 ≤ risk a ε N x + risk b ε N (mimic a b N x) := by
  classical
  rw [risk,risk,mimic_law a b le_rfl,Single.Instrument.mass,Single.Instrument.mass,
    bad,bad,Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  apply le_trans (le_of_eq ((instrument a N).born_unit hx).symm)
  apply Finset.sum_le_sum
  intro e _
  have hp : 0 ≤ (instrument a N).born x e := sq_nonneg _
  split_ifs with ha hb hb
  · exfalso
    have hl := abs_lt.mp ha.2
    have hu := abs_lt.mp hb.2
    exact (not_lt.mpr hsep) (abs_lt.mpr ⟨by linarith,by linarith⟩)
  · simp
  · simp
  · exact le_add_of_nonneg_left hp

theorem adversarial {ε : ℝ} (hε : 0 < ε) (hsep : 2*ε ≤ |a-b|) (hx : ‖x‖ = 1) :
    Tendsto (fun N => risk b ε N (mimic a b N x)) atTop (𝓝 1) := by
  have ht := (consistent a x hε).const_sub 1
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds ?_ ?_
  · intro N
    exact sub_le_iff_le_add'.mpr (risk_sum hsep N hx)
  · intro N
    exact ((instrument b N).mass_bounds (by rw [LinearIsometryEquiv.norm_map,hx] :
      ‖mimic a b N x‖ = 1) _).2

#print axioms risk_sum
#print axioms adversarial

end ADM.Gowdy.VolumeUV.Field
