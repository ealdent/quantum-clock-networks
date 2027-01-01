import GowdyVolumeUVReverseEndpoint

/-! # A single unprojected step has strict reverse detector gain -/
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

variable {U : ℝ → ℝ → Op State} {L : ℝ → ℝ → ℂ} {v C K : ℝ} {f : Weyl.H}
  {S : Set ℝ} {c : ℝ}

theorem mesh_size {D n : ℕ} (hd : 0 < D) (hn : 0 < n) (C v : ℝ) :
    (n:ℝ)/((D*n:ℕ):ℝ) = 1/(D:ℝ) ∧
    (n:ℝ)*(v/((D*n:ℕ):ℝ)) + 2*((n:ℝ)*C/((D*n:ℕ):ℝ)) = (v+2*C)/D := by
  push_cast
  constructor <;> field_simp

theorem mesh_prob (A : ℝ) {D : ℕ} (hd : 0 < D) {g : Weyl.H} (hg : ‖g‖ = 1) (c : ℝ) :
    Tendsto (fun n : ℕ => cdf (tensor g Ω) (c + delta (A+0) (A+1/(D:ℝ)) * «partial» (D*n)))
      atTop (𝓝 1) := by
  have h := cdf_top (tensor g Ω)
  rw [tensor_norm,hg,vacuum_unit,one_mul,one_pow] at h
  have hl : Tendsto (fun n => D*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hd) tendsto_id
  have ht := (drift_top (show A+0 < A+1/(D:ℝ) by gcongr; positivity)).comp hl
  exact h.comp (tendsto_atTop_add_const_left _ c ht)

/-- No measurements or projections intervene in the selected step. -/
def Reversal (U : ℝ → ℝ → Op State) (S : Set ℝ) (c v : ℝ) (n m : ℕ) : Prop :=
  ∃ j : ℕ, j < n ∧ ∃ g : Weyl.H, ‖g‖ = 1 ∧ (∀ᵐ k : ℝ, k ∉ S → g k = 0) ∧
    cdf (tensor g Ω) c + v/m <
      cdf (U ((j:ℝ)/m) (((j+1:ℕ):ℝ)/m) (tensor g Ω)) c

theorem Realizes.gain (h : Realizes U L) {A : ℝ} (hC : 0 ≤ C)
    (hs : Step (fromTime U A) Ω K C (fun t => primitive (A+t)) «partial» (fun t => L (A+t)))
    (hb : ∀ᵐ k : ℝ, K < |k| → f k = 0)
    (hf : ∀ᵐ k : ℝ, k ∉ S → f k = 0) (hu : ‖f‖ = 1)
    (hv : 0 ≤ v) {D : ℕ} (hd : 0 < D)
    (hd' : cdf (tensor f Ω) c + (v+2*C)/D < 1) :
    ∀ᶠ n : ℕ in atTop, Reversal (fromTime U A) S c v n (D*n) := by
  obtain ⟨g,hg,hfg⟩ := h.endpoint (A+0) (A+1/(D:ℝ)) f
  have hgu := hg.trans hu
  have hlim := (mesh_prob A hd hgu c).eventually (lt_mem_nhds hd')
  filter_upwards [eventually_gt_atTop 0,hlim] with n hn he
  have hm := Nat.mul_pos hd hn
  have hnm := Nat.le_mul_of_pos_left n hd
  obtain ⟨ht,hr⟩ := mesh_size hd hn C v
  have hl := h.compressed_lower hC hs hb hgu hfg hm hnm ht c
  refine VolumeUVGain.gain_tensor (U := fromTime U A) vacuum_unit (fun a b => h.locality (A+a) (A+b)) hf hu hm hn hnm hv ?_
  change cdf (tensor f Ω) c + (v+2*C)/D <
    cdf (tensor g Ω) (c + delta (A+0) (A+1/(D:ℝ)) * «partial» (D*n)) at he
  linarith only [hr,hl,he]

#print axioms mesh_size
#print axioms mesh_prob
#print axioms Reversal
#print axioms Realizes.gain

end ADM.Gowdy.VolumeUV
