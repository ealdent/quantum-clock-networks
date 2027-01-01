import GowdyVolumeUVFlowCut
import GowdyVolumeUVRigid

/-! # Escape and the necessary and sufficient calibration selected by one packet -/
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

theorem drift_top {a b : ℝ} (hab : a < b) :
    Tendsto (fun J => delta a b * «partial» J) atTop atTop :=
  partial_tendsto.const_mul_atTop (delta_pos hab)

theorem drift_bot {a b : ℝ} (hab : b < a) :
    Tendsto (fun J => delta a b * «partial» J) atTop atBot := by
  have h := tendsto_neg_atTop_atBot.comp (drift_top hab)
  simpa only [Function.comp_def,← neg_mul,show -delta b a = delta a b by unfold delta; ring] using h

theorem escape {a b : ℝ} (hab : a < b) (r : ℝ → ℝ) (x : State) (c : ℝ) :
    Tendsto (fun J => cdf (raw r J a b x) c) atTop (𝓝 0) := by
  simp only [raw_shift]
  exact VolumeUVCdf.cdf_escape (cut_tendsto r a b x) (drift_top hab) c

theorem escape_back {a b : ℝ} (hab : b < a) (r : ℝ → ℝ) (x : State) (c : ℝ) :
    Tendsto (fun J => cdf (raw r J a b x) c) atTop (𝓝 (‖x‖^2)) := by
  have e := VolumeUVCdf.cdf_escape_bot (cut_tendsto r a b x) (drift_bot hab) c
  simp only [raw_shift]
  simpa only [LinearIsometryEquiv.norm_map] using e

open ArealFree (W)

theorem residual_eq (q : ℕ → ℝ) (r : ℝ → ℝ) (J : ℕ) (a b : ℝ) (x : State) :
    W 0 (-q J) (raw r J a b x) =
      W 0 (delta a b * «partial» J - q J) (cut r J a b x) := by
  rw [raw_shift,ArealFree.W_mul,mul_zero,zero_mul,sub_zero,zero_div,phase_zero,one_smul,
    zero_add,add_comm,sub_eq_add_neg]

/-- It suffices to ask for a proper limiting law for one fixed unit input.
The same finite residual then gives strong convergence on every input. -/
theorem counterterm_iff (q : ℕ → ℝ) (r : ℝ → ℝ) (a b : ℝ) {x : State} (hx : ‖x‖ = 1) :
    (∃ M : ℝ → ℝ, Tendsto M atBot (𝓝 0) ∧ Tendsto M atTop (𝓝 1) ∧
      ∀ c, Tendsto (fun J => cdf (W 0 (-q J) (raw r J a b x)) c) atTop (𝓝 (M c))) ↔
    ∃ u : ℝ, Tendsto (fun J => delta a b * «partial» J - q J) atTop (𝓝 u) := by
  simp only [residual_eq]
  exact VolumeUVRigid.cdf_iff (cut_tendsto r a b x)
    ((flow r a b).norm_map x |>.trans hx) _

theorem renormalized {q : ℕ → ℝ} {a b u : ℝ}
    (h : Tendsto (fun J => delta a b * «partial» J - q J) atTop (𝓝 u))
    (r : ℝ → ℝ) (x : State) :
    Tendsto (fun J => W 0 (-q J) (raw r J a b x)) atTop (𝓝 (W 0 u (flow r a b x))) := by
  simp only [residual_eq]
  have hw : ContinuousAt (fun p : ℝ × ℝ × State => W p.1 p.2.1 p.2.2)
      (0,u,flow r a b x) := ArealFree.W_joint.continuousAt
  have hw' := hw.tendsto.comp ((tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds
    (h.prodMk_nhds (cut_tendsto r a b x)))
  simp only [Function.comp_def] at hw'
  exact hw'

#print axioms drift_top
#print axioms drift_bot
#print axioms escape
#print axioms escape_back
#print axioms residual_eq
#print axioms counterterm_iff
#print axioms renormalized

end ADM.Gowdy.VolumeUV
