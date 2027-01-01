import GowdyVolumeUVFieldUniform

/-! # Uniform consistency over compact families of continuous histories -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Field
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
variable {b L U : ℝ}


open VolumeUVDirect (constLift constLift_ae constLift_mean)
variable {x y : State} {N n : ℕ}

theorem uniform_risk {K : Set State} {J : Set ℝ} (hK : IsCompact K) (hJ : IsCompact J)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ x ∈ K, ∀ b ∈ J, risk b ε N x < δ := by
  rcases J.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨t,_,ht⟩ := hJ.exists_isMinOn hne (gap_cont ε).continuousOn
  have hg := gap_pos t hε
  filter_upwards [eventually_gt_atTop 0,uniform_budget hK
    (show 0 < δ * gap t ε^2 by positivity)] with N hn hu x hx b hb
  refine (risk_bound b hε hn x).trans_lt ?_
  rw [div_lt_iff₀ (sq_pos_of_pos (gap_pos b hε))]
  exact (hu x hx b).trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hg.le (ht hb) 2) hδ.le)

theorem uniform_history (D : Dynamics State) (a : ℝ) {K : Set State} {J : Set ℝ}
    (hK : IsCompact K) (hJ : IsCompact J) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ x ∈ K, ∀ b ∈ J, risk b ε N (D.U a b x) < δ := by
  have hc : Continuous (fun p : ℝ × State => D.U a p.1 p.2) :=
    D.joint.comp (continuous_const.prodMk continuous_id)
  filter_upwards [uniform_risk ((hJ.prod hK).image hc) hJ hε hδ] with N hn x hx b hb
  exact hn _ ⟨(b,x),⟨hb,hx⟩,rfl⟩ b hb

theorem read_history (D : Dynamics State) (a : ℝ) (x : State) (L U : ℝ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ b ∈ Icc L U, risk b ε N (D.U a b x) < δ :=
  (uniform_history D a (isCompact_singleton (x := x)) isCompact_Icc hε hδ).mono
    (fun _ h => h x rfl)

#print axioms uniform_risk
#print axioms uniform_history
#print axioms read_history

end ADM.Gowdy.VolumeUV.Field
