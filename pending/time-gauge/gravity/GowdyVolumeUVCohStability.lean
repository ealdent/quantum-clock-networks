import GowdyVolumeUVCohSlice

/-! # No continuous binary test separates all preparations with a uniform margin -/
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

open ArealEnergy (integrable_norm_sq integral_norm_sq)
variable {X Y Z : State}


theorem near_unit (s b : ℝ) (hx : ‖X‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y ∈ prepared s b, ‖Y‖ = 1 ∧ dist X Y < ε := by
  obtain ⟨Z,hz,hd⟩ := (prepared_dense s b).exists_dist_lt X
    (show 0 < min 1 (ε/2) by positivity)
  have hr := abs_norm_sub_norm_le X Z
  rw [hx,← dist_eq_norm] at hr
  have ht := hr.trans_lt hd
  have hn : Z ≠ 0 := by
    intro he
    rw [he,norm_zero,sub_zero,abs_one] at ht
    exact (lt_irrefl _) (ht.trans_le (min_le_left _ _))
  let Y := (‖Z‖:ℂ)⁻¹ • Z
  have hy : ‖Y‖ = 1 := norm_smul_inv_norm hn
  have he : (‖Z‖:ℂ) • Y = Z := by
    unfold Y
    rw [smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr hn)),one_smul]
  refine ⟨Y,?_,hy,?_⟩
  · change frame b ((‖Z‖:ℂ)⁻¹ • Z) ∈ allData s b
    rw [map_smul]
    exact (allData s b).smul_mem _ hz
  · have hh : Y - Z = (1 - ‖Z‖ : ℝ) • Y := by
      rw [sub_smul,one_smul,← Complex.coe_smul,he]
    have ha : dist Z Y ≤ dist X Z := by
      rw [dist_comm,dist_eq_norm,hh,norm_smul,hy,mul_one,Real.norm_eq_abs]
      exact hr
    exact (dist_triangle X Z Y).trans_lt (by linarith [(lt_min_iff.mp hd).2])

theorem indistinguishable (s b : ℝ) (hx : ‖X‖ = 1) (p : State → ℝ) (hp : ContinuousAt p X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Y ∈ prepared s b, ‖Y‖ = 1 ∧ |p X - p Y| < ε := by
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp hp ε hε
  obtain ⟨Y,hy,hu,hd⟩ := near_unit s b hx hδ
  exact ⟨Y,hy,hu,by rw [← Real.dist_eq,dist_comm]; exact hc (by rwa [dist_comm])⟩

theorem no_margin (s b : ℝ) (hx : ‖X‖ = 1) (p : State → ℝ) (hp : ContinuousAt p X)
    {r : ℝ} (hr : r < 1/2) (ha : 1-r ≤ p X) :
    ∃ Y ∈ prepared s b, ‖Y‖ = 1 ∧ r < p Y := by
  obtain ⟨Y,hy,hu,hd⟩ := indistinguishable s b hx p hp
    (show 0 < 1-2*r by linarith)
  exact ⟨Y,hy,hu,by linarith [(abs_lt.mp hd).2]⟩

#print axioms near_unit
#print axioms indistinguishable
#print axioms no_margin

end ADM.Gowdy.VolumeUV.Coherence
