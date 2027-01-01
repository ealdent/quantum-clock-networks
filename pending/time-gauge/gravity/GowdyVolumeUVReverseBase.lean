import GowdyVolumeUVReverseStart

/-! # An arbitrary endpoint phase and the short-time signal -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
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
open VolumeUVZeno (compressed factor Step Locality project_inner)
open VolumeUVCdf (cdf_shift cdf_top cdf_bot)

/-- All identities are in L² or almost everywhere per input. No joint
regularity, choice of measurable phase in time or derivative is assumed. -/
structure Realizes (U : ℝ → ℝ → Op State) (L : ℝ → ℝ → ℂ) : Prop where
  unit : ∀ t, ∀ᵐ k : ℝ, ‖L t k‖ = 1
  action : ∀ a b (x : State), ∀ᵐ k : ℝ,
    U a b x k = (L b k * conj (L a k)) • tower k a b (x k)

variable {U : ℝ → ℝ → Op State} {L : ℝ → ℝ → ℂ}

theorem realizes_flow (r : ℝ → ℝ) :
    Realizes (flow r) (fun t k => phase (k*r t)) where
  unit t := Eventually.of_forall fun k => phase_norm _
  action a b x := by
    filter_upwards [flow_ae r a b x] with k hk
    rw [hk,mul_sub,sub_eq_add_neg,phase_add,← Weyl.phase_star]
    rfl

theorem Realizes.locality (h : Realizes U L) : Locality U := by
  intro a b x
  filter_upwards [h.action a b x] with k hk hz
  rw [hk,hz,map_zero,smul_zero]

theorem Realizes.unit_pair (h : Realizes U L) (a b : ℝ) :
    ∀ᵐ k : ℝ, ‖L b k * conj (L a k)‖ = 1 := by
  filter_upwards [h.unit a,h.unit b] with k ha hb
  rw [norm_mul,Complex.norm_conj,ha,hb,one_mul]

theorem Realizes.short (h : Realizes U L) (A K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ Step (fromTime U A) Ω K C (fun t => primitive (A+t)) «partial» (fun t => L (A+t)) := by
  obtain ⟨C,hC,hs⟩ := short_from A K
  refine ⟨C,hC,?_⟩
  intro a b m ha hab hb hm hm' x
  unfold fromTime
  filter_upwards [k_nonzero,h.action (A+a) (A+b) x,h.unit_pair (A+a) (A+b)] with k hk he hu
  intro hK z hz
  have h₀ := hs hm (by rw [abs_of_nonneg ha]; exact hab.le.trans hb : |a| ≤ 1)
    (by rwa [abs_of_nonneg (ha.trans hab.le)] : |b| ≤ 1)
    (by rwa [abs_of_pos (sub_pos.mpr hab)]) hk hK
  rw [he,hz,map_smul,inner_smul_right,inner_smul_right,factor,← delta_eq]
  rw [mul_assoc (L (A+b) k * _),← mul_sub,mul_comm z,← sub_mul,norm_mul,hu,one_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right h₀ (norm_nonneg _)

#print axioms Realizes
#print axioms realizes_flow
#print axioms Realizes.locality
#print axioms Realizes.unit_pair
#print axioms Realizes.short

end ADM.Gowdy.VolumeUV
