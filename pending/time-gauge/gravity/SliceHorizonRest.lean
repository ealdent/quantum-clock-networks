import SliceHorizonFlat

/-! # Horizontal slices remain in the expanding patch precisely until the conformal edge -/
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
theorem rest_undo (s : ℝ) : undo 0 s = 0 := by
  classical
  let candidate := fun V : Vec R =>
    if h : ∃ d, DiffJet.Three.Inverse V d then h.choose else 0
  have h : candidate ((0:ℝ) • 0) = 0 := undo_zero 0
  change candidate (s • 0) = 0
  rwa [smul_zero] at h ⊢

theorem rest_push (f : R) (s : ℝ) : pushSlot 0 f s = f := by
  rw [pushSlot,rest_undo,jac_zero,one_mul]
  apply eval_ext
  intro x
  change eval (mark (undo 0 s) x) f = _
  rw [rest_undo,mark_zero]

theorem flat_step (hc : 0 < hubble c) (z : ℝ) (F : Data) (s : ℝ) :
    step c (flat z,F) s = (flat (shrink c s * z),F) := by
  simp only [step,flat_stepHeight hc,flat_stepV,pushDensity,rest_push]

theorem flat_chart (hc : 0 < hubble c) : Charted c (flat z) ↔ z < 0 := by
  constructor
  · intro h
    have hp := h.positive 0
    rw [reciprocalScale,if_neg hc.ne',map_smul,smul_eq_mul,flat_eval] at hp
    by_contra! hz
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hz).not_gt hp
  intro hz
  refine ⟨flat_space _,fun x => ?_⟩
  rw [reciprocalScale,if_neg hc.ne',map_smul,smul_eq_mul,flat_eval]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos hc) hz

theorem flat_safe (hc : 0 < hubble c) (hz : z < 0) {s : ℝ} (hp : 0 < shrink c s) :
    Safe c (flat z) s := by
  intro r hr
  have hl : 0 < shrink c r := hp.trans_le
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hr.2 hc.le) 1)
  constructor
  · rw [flat_stepHeight hc,flat_chart hc]
    exact mul_neg_of_pos_of_neg hl hz
  · simpa only [flat_stepV,smul_zero,rest_undo] using (undo_inverse 0).self_of_nhds
  · intro x
    rw [← jac_eval,flat_stepV,smul_zero,jac_zero,map_one]
    exact zero_lt_one
  intro x f
  rw [← jac_eval,flat_stepV,smul_zero,jac_zero,map_one,mul_one,mark_zero,rest_push]
#print axioms rest_undo
#print axioms rest_push
#print axioms flat_step
#print axioms flat_chart
#print axioms flat_safe

end ADM.Slice.GraphFlux.ProperNormal.Horizon
