import TorusParityLipschitz

/-! # Launch control for a two-sided physical clock -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveParity
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open InsideWave Short WaveRead AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open TorusRead (Ramp)
variable {A : Family} {p : ℝ → ↥neutral} {C κ L : ℝ} {α : Labels}

theorem generator_change (ha : Stable A s) :
    Tendsto (fun z : ℝ × ℝ => ‖(A z.1).H (s+z.1*z.2) - (A z.1).H s‖) zoom (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,hm⟩ := ha _ (half_pos he)
  have hh : ∀ᶠ z : ℝ × ℝ in zoom, 0 < z.1 := tendsto_fst.eventually self_mem_nhdsWithin
  have hs := time_zero.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < δ by simpa))
  filter_upwards [hh,hs] with z hz h
  rw [dist_zero_right,norm_norm]
  exact (hm _ hz _ (by rwa [add_sub_cancel_left])).trans_lt (half_lt_self he)

theorem drift (k : Site) (ha : Stable A s) (hc : Center A s α L) (κ : ℝ)
    (hp : ∀ h > 0, ‖p h‖ = 1) :
    Tendsto (fun z : ℝ × ℝ =>
      deriv (reading k A κ s z.1 (p z.1)) z.2 - deriv (reading k A κ s z.1 (p z.1)) 0)
      zoom (𝓝 0) := by
  obtain ⟨M,hM,δ,hd,hg⟩ := local_bound ha hc
  let x := fun h => launch k (p h)
  have hu : ∀ h > 0, ‖x h‖ = 1 := fun h hh => (launch_norm k _).trans (hp _ hh)
  have hm := (((motion ha hc hu κ).const_mul (2*M)).add (generator_change ha)).const_mul |κ|
  rw [mul_zero,zero_add,mul_zero] at hm
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hm)
  have hh : ∀ᶠ z : ℝ × ℝ in zoom, 0 < z.1 := tendsto_fst.eventually self_mem_nhdsWithin
  have hs := time_zero.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < δ by simpa))
  filter_upwards [hh,hs] with z hz h
  let t := s+z.1*z.2
  let y := path A κ s z.1 (x z.1) z.2
  have hy : ‖y‖ = 1 := (path_norm A κ s _ _ _).trans (hu _ hz)
  have ht := hg _ hz t (by unfold t; rwa [add_sub_cancel_left])
  rw [(derivative k A κ s _ hz _).deriv,(derivative k A κ s _ hz 0).deriv,
    path_start,mul_zero,add_zero,← mul_sub,Real.norm_eq_abs,abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  apply (abs_sub_le _ (velocity k ((A z.1).H t) (x z.1)) _).trans
  refine add_le_add ((velocity_state k _ (hu _ hz) hy).trans ?_) (velocity_energy k _ _ (hu _ hz))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht zero_le_two) (norm_nonneg _)

#print axioms generator_change
#print axioms drift

end ADM.Quantum.TorusAtlas.Clip.WaveParity
