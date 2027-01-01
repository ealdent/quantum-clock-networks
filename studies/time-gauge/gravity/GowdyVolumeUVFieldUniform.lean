import GowdyVolumeUVFieldRisk

/-! # Uniform error control on compact sets of inputs -/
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

theorem uniform_gate (x : State) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N in atTop, ∀ b, ‖residual b N x‖ < δ := by
  have he (N : ℕ) : ∃ a, (‖residual a N x‖ < δ → ∀ b, ‖residual b N x‖ < δ) := by
    by_cases h : ∀ b, ‖residual b N x‖ < δ
    · exact ⟨0,fun _ => h⟩
    push_neg at h
    obtain ⟨a,ha⟩ := h
    exact ⟨a,fun h' => False.elim ((not_lt.mpr ha) h')⟩
  choose B hb using he
  exact ((varying B x).norm.eventually (gt_mem_nhds (by simpa using hd : ‖(0:State)‖ < δ))).mono hb

theorem uniform_residual {K : Set State} (hK : IsCompact K) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N in atTop, ∀ x ∈ K, ∀ b, ‖residual b N x‖ < δ := by
  obtain ⟨t,_,ht⟩ := hK.elim_nhds_subcover (fun x => Metric.ball x (δ/3))
    (fun x _ => Metric.ball_mem_nhds _ (by positivity))
  have hv : ∀ᶠ N in atTop, ∀ y ∈ t, ∀ b, ‖residual b N y‖ < δ/3 :=
    (eventually_all_finset t).mpr fun y _ => uniform_gate y (by positivity)
  filter_upwards [hv] with N hn x hx b
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (ht hx)
  have hdist := residual_dist b N x y
  have hl := norm_le_norm_sub_add (residual b N x) (residual b N y)
  rw [dist_eq_norm] at hdist
  change dist x y < δ/3 at hxy
  linarith only [hl,hn y hy b,hdist,hxy]

theorem uniform_budget {K : Set State} (hK : IsCompact K) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N in atTop, ∀ x ∈ K, ∀ b, budget b N x < δ := by
  obtain ⟨L,hL⟩ := hK.exists_bound_of_continuousOn (f := fun x => x) continuousOn_id
  have hv : Tendsto (fun N : ℕ => L^2 / (N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hv.eventually (gt_mem_nhds (half_pos hd)),
    uniform_residual hK (show 0 < Real.sqrt (δ/2) by positivity)] with N hn ht x hx b
  have h₁ := (Real.lt_sqrt (norm_nonneg _)).mp (ht x hx b)
  have h₂ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hL x hx) 2)
    (show 0 ≤ (N:ℝ) by positivity)
  unfold budget
  linarith only [hn,h₁,h₂]

#print axioms uniform_gate
#print axioms uniform_residual
#print axioms uniform_budget

end ADM.Gowdy.VolumeUV.Field
