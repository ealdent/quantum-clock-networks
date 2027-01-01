import GowdyVolumeUVUniqueComm

/-! # Every implementation of the pair observables admits vacuum reversals -/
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

variable {U : ℝ → ℝ → Op State}

theorem Implements.slices (h : Implements U) (t : ℝ) :
    ∃ L : ℝ → ℂ, (∀ᵐ k : ℝ, ‖L k‖ = 1) ∧
      ∀ x : State, ∀ᵐ k : ℝ, U 0 t x k = L k • tower k 0 t (x k) := by
  obtain ⟨L,hL,he⟩ := h.relative t
  refine ⟨L,hL,fun x => ?_⟩
  filter_upwards [he x,difference_ae U t x] with k hr hu
  have ht := congrArg (tower k 0 t) (hu.symm.trans hr)
  rw [tower_comp,tower_self,map_smul] at ht
  exact ht

theorem Implements.realizes (h : Implements U) : ∃ L, Realizes U L := by
  choose L hu he using h.slices
  refine ⟨L,hu,?_⟩
  intro a b x
  let y := (U 0 a).symm x
  have hay : U 0 a y = x := (U 0 a).apply_symm_apply _
  have hby : U 0 b y = U a b x := by rw [← h.compose 0 a b,hay]
  filter_upwards [he a y,he b y,hu a] with k ha hb hk
  rw [hay] at ha
  rw [hby] at hb
  rw [hb,ha,map_smul,tower_comp,smul_smul,mul_assoc,phase_cancel hk,mul_one]

theorem implements_iff (U : ℝ → ℝ → Op State) :
    Implements U ↔ ∃ L, Realizes U L :=
  ⟨Implements.realizes,fun ⟨_,h⟩ => h.implements⟩

theorem Implements.reversal (h : Implements U) {l u A B v : ℝ}
    (hlu : l < u) (hAB : A < B) (c : ℝ) (hv : 0 ≤ v) :
    Reverses U l u A B c v := by
  obtain ⟨_,hL⟩ := h.realizes
  exact hL.reversal hlu hAB c hv

theorem implements_flow (r : ℝ → ℝ) : Implements (flow r) :=
  (realizes_flow r).implements

#print axioms Implements.slices
#print axioms Implements.realizes
#print axioms implements_iff
#print axioms Implements.reversal
#print axioms implements_flow

end ADM.Gowdy.VolumeUV
