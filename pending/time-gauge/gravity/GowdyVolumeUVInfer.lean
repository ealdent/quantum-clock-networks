import GowdyVolumeUVInferNorm
import GowdyVolumeUVHighOpposite

/-! # Momentum conservation is a consequence of the one-pair laws -/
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
open Product (site)
open ArealFree (lift)
open VolumeUVComm (tensor_exists)

variable {U : ℝ → ℝ → Op State}

theorem Propagates.norm_from_zero (h : Propagates U) (t : ℝ) (x : State) :
    ∀ᵐ k : ℝ, ‖U 0 t x k‖ = ‖x k‖ := by
  obtain ⟨L,hL,he⟩ := h.relative t
  filter_upwards [difference_ae U t x,he x,hL] with k ht hx hk
  have hh := congrArg norm (ht.symm.trans hx)
  rwa [LinearIsometryEquiv.norm_map,norm_smul,hk,one_mul] at hh

theorem Propagates.conserves (h : Propagates U) (a b : ℝ) (x : State) :
    ∀ᵐ k : ℝ, ‖U a b x k‖ = ‖x k‖ := by
  let y := (U 0 a).symm x
  have hay : U 0 a y = x := (U 0 a).apply_symm_apply _
  have hby : U 0 b y = U a b x := by rw [← h.compose 0 a b,hay]
  filter_upwards [h.norm_from_zero a y,h.norm_from_zero b y] with k ha hb
  rw [hay] at ha
  rw [hby] at hb
  exact hb.trans ha.symm

theorem Propagates.momentum (h : Propagates U) : Locality U := by
  intro a b x
  filter_upwards [h.conserves a b x] with k he hk
  exact norm_eq_zero.mp (he.trans (norm_eq_zero.mpr hk))

theorem Propagates.implements (h : Propagates U) : Implements U :=
  ⟨h.momentum,h.compose,h.pair⟩

theorem propagates_iff (U : ℝ → ℝ → Op State) :
    Propagates U ↔ ∃ L, Realizes U L :=
  ⟨fun h => h.implements.realizes,fun h => ((implements_iff U).mpr h).propagates⟩

theorem Propagates.opposite (h : Propagates U) {l u A B v : ℝ}
    (hlu : l < u) (hAB : A < B) (c : ℝ) (hv : 0 ≤ v) :
    Opposite U l u A B c v :=
  h.implements.opposite hlu hAB c hv

#print axioms Propagates.norm_from_zero
#print axioms Propagates.conserves
#print axioms Propagates.momentum
#print axioms Propagates.implements
#print axioms propagates_iff
#print axioms Propagates.opposite

end ADM.Gowdy.VolumeUV
