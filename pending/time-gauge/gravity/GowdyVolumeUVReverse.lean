import GowdyVolumeUVReverseBand

/-! # Arbitrarily fast vacuum reversals on arbitrary momentum and time intervals -/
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

open Set

/-- The launch, interval and normalized envelope are selected by the
theorem. The requested threshold, time window and band are fixed first. -/
def Reverses (U : ℝ → ℝ → Op State) (l u A B c v : ℝ) : Prop :=
  ∃ a b : ℝ, A ≤ a ∧ a < b ∧ b < B ∧ ∃ g : Weyl.H, ‖g‖ = 1 ∧
    (∀ᵐ k : ℝ, k ∉ Icc l u → g k = 0) ∧
    cdf (tensor g Ω) c + v*(b-a) < cdf (U a b (tensor g Ω)) c

variable {U : ℝ → ℝ → Op State} {L : ℝ → ℝ → ℂ} {l u A B v : ℝ}

theorem Realizes.reversal (h : Realizes U L) (hlu : l < u) (hAB : A < B)
    (c : ℝ) (hv : 0 ≤ v) : Reverses U l u A B c v := by
  have ht : Tendsto (fun D : ℕ => 1/(D:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨D,hmesh,hD,hsize⟩ := ((h.mesh_interval hlu A c hv).and
    ((eventually_gt_atTop (0:ℕ)).and (ht.eventually_lt_const (sub_pos.mpr hAB)))).exists
  obtain ⟨n,hg,hn⟩ := (hmesh.and (eventually_gt_atTop 0)).exists
  obtain ⟨j,hj,g,hgu,hgs,hgain⟩ := hg
  let m := D*n
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hD hn)
  let a := A + (j:ℝ)/m
  let b := A + ((j+1:ℕ):ℝ)/m
  have hp : A ≤ a := le_add_of_nonneg_right (by positivity)
  have hq : a < b := add_lt_add_left
    ((div_lt_div_iff_of_pos_right hm).mpr (Nat.cast_lt.mpr j.lt_succ_self)) _
  have hr : b < B := by
    have hb : ((j+1:ℕ):ℝ)/m ≤ (n:ℝ)/m :=
      (div_le_div_iff_of_pos_right hm).mpr (Nat.cast_le.mpr hj)
    have ht' : (n:ℝ)/m = 1/(D:ℝ) := (mesh_size hD hn 0 0).1
    unfold b
    linarith only [ht',hb,hsize]
  refine ⟨a,b,hp,hq,hr,g,hgu,hgs,?_⟩
  have he : b-a = 1/m := by
    unfold b a
    rw [add_sub_add_left_eq_sub, ← sub_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_left]
  rw [he,mul_one_div]
  exact hgain

theorem calibrated_reversal (r : ℝ → ℝ) (hlu : l < u) (hAB : A < B) (c : ℝ) (hv : 0 ≤ v) :
    Reverses (flow r) l u A B c v := (realizes_flow r).reversal hlu hAB c hv

#print axioms Reverses
#print axioms Realizes.reversal
#print axioms calibrated_reversal

end ADM.Gowdy.VolumeUV
