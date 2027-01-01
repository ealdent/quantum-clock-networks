import GowdyVolumeUVCohComm
import GowdyProductEntryTail
import GowdyVolumeUVGeoVac

/-! # A rate of decay for every pair of Hamiltonian domain vectors -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Coherence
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
open Product (Word slot reference)
variable {f : Word ground} {b L U : ℝ}


open Product (entry entry_ket entry_le entry_inner)
variable {x y z w : Radiation} {n : ℕ}

theorem probe_le (n i j : ℕ) (x : Radiation) : ‖probe n i j x‖ ≤ ‖x‖ := by
  simpa only [ket_norm,one_mul,probe] using entry_le ground n (ket i) (ket j) x

theorem probe_tail (i j : ℕ) (x z : Radiation) :
    Tendsto (fun n => ⟪x,probe n i j z⟫_ℂ) atTop (𝓝 (ket 0 j * ket i 0 * ⟪x,z⟫_ℂ)) := by
  have ht := Product.tail_site_limit ground (fun n => probe n i j) (C := 1)
    (fun n y => by rw [one_mul]; exact probe_le n i j y) tendsto_const_nhds
    (Product.tail_entry_value ground (fun n => probe n i j)
      (fun _ => ket i) (fun _ => ket j) (fun n => entry_ket ground n (ket i) (ket j))) x z
  simpa only [ground,coord] using ht

theorem probe_vanish (x z : Radiation) :
    Tendsto (fun n => ⟪x,probe n 0 1 z⟫_ℂ) atTop (𝓝 0) := by
  simpa [ket_apply] using probe_tail 0 1 x z

theorem mixing_tail (x z : Radiation) :
    Tendsto (fun n => ⟪x,mixing n z⟫_ℂ) atTop (𝓝 (-⟪x,z⟫_ℂ)) := by
  simp only [mixing,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    inner_sub_right,inner_smul_right]
  simpa [ket_apply] using ((((probe_tail 1 1 x z).sub (probe_tail 0 0 x z)).sub
    ((probe_tail 0 2 x z).const_mul (2:ℂ))).sub ((probe_vanish x z).const_mul (2:ℂ)))

theorem scaled_rate (k b : ℝ) (n : ℕ) :
    ((n:ℝ)+1) * shearRate (omega k n) b = 2 * shearScale b * k := by
  rw [shearRate_omega,shearScale]
  field_simp
  ring

theorem rate_vanish (k b : ℝ) :
    Tendsto (fun n => shearRate (omega k n) b) atTop (𝓝 0) := by
  have hn := tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ))
  refine (tendsto_const_nhds.div_atTop hn (a := 2*shearScale b*k)).congr' ?_
  exact Eventually.of_forall fun n => (div_eq_iff (by positivity : (n:ℝ)+1 ≠ 0)).mpr
    (by rw [mul_comm (shearRate _ _),scaled_rate])

theorem scaled_entry (hk : k ≠ 0) (n : ℕ)
    (hx : (x,y) ∈ rowGraph s k b) (hz : (z,w) ∈ rowGraph s k b) :
    ((n:ℂ)+1)*⟪x,probe n 0 1 z⟫_ℂ = ((2*shearScale b*k:ℝ):ℂ) *
      (⟪x,probe n 0 1 w⟫_ℂ - ⟪y,probe n 0 1 z⟫_ℂ +
      ((shearRate (omega k n) b:ℂ)/4)*⟪x,mixing n z⟫_ℂ) := by
  have hm : ((2*shearScale b*k:ℝ):ℂ) * ((omega k n:ℂ)*(Real.exp b:ℂ)) = (n:ℂ)+1 := by
    rw [← scaled_rate k b n,Complex.ofReal_mul,mul_assoc,← Complex.ofReal_mul,
      ← Complex.ofReal_mul,shearRate_mul (omega_ne hk n)]
    simp
  rw [comm_graph hk n hx hz,bracket,inner_add_right,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,inner_sub_right,
    inner_smul_right,inner_smul_right,← hm]
  ring

theorem regular_decay (hk : k ≠ 0)
    (hx : (x,y) ∈ rowGraph s k b) (hz : (z,w) ∈ rowGraph s k b) :
    Tendsto (fun n : ℕ => ((n:ℂ)+1)*⟪x,probe n 0 1 z⟫_ℂ) atTop (𝓝 0) := by
  simp_rw [scaled_entry hk _ hx hz]
  simpa using (((probe_vanish x w).sub (probe_vanish y z)).add
    (((rate_vanish k b).ofReal.div_const (4:ℂ)).mul (mixing_tail x z))).const_mul
      ((2*shearScale b*k:ℝ):ℂ)

#print axioms probe_le
#print axioms probe_tail
#print axioms probe_vanish
#print axioms mixing_tail
#print axioms scaled_rate
#print axioms rate_vanish
#print axioms scaled_entry
#print axioms regular_decay

end ADM.Gowdy.VolumeUV.Coherence
