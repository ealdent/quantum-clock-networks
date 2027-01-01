import TorusShortCurrent

/-! # Uniform first derivatives of all the two-packet interference measurements -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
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

variable {s c a : ℝ} {u : Atlas s c}

open TorusRead (balanced balanced_unit)
variable {A : Family} {α β : Labels} {L K κ D : ℝ} {p q : ℝ → ↥neutral}

def detector (p q : ℝ → ↥neutral) (r : ℂ) (h : ℝ) := balanced (p h) (q h) r

theorem small_step {δ : ℝ} (hd : 0 < δ) (s D : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ v ∈ Icc 0 D, |s+h*v-s| < δ := by
  have ht : Tendsto (fun h : ℝ => h*D) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).mul_const D
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hd)] with h hh hm v hv
  change 0 < h at hh
  rw [add_sub_cancel_left,abs_of_nonneg (mul_nonneg hh.le hv.1)]
  exact (mul_le_mul_of_nonneg_left hv.2 hh.le).trans_lt hm

theorem scaled_residual (ha : Stable A s) (hc : Center A s α L) (hp : Localized α p)
    (D : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ v ∈ Icc 0 D,
      ‖(A h).H (s+h*v) (p h) - (L:ℂ) • p h‖ ≤ ε := by
  obtain ⟨δ,hd,hg⟩ := near ha hc hp he
  filter_upwards [small_step hd s D,hg] with h hh hz v hv using hz _ (hh v hv)

theorem fringe_current (ha : Stable A s) (hl : Center A s α L) (hk : Center A s β K)
    (hp : Localized α p) (hq : Localized β q) (ho : ∀ h > 0, ⟪p h,q h⟫_ℂ = 0)
    (κ : ℝ) (hD : 0 ≤ D) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v ∈ Icc 0 D, ∀ r : ℂ, ‖r‖ = 1 →
      |deriv (scan A κ s (detector p q r) (plus p q) h) v -
        κ*(K-L)/2 * (conj r * phasor κ (K-L) v).im| ≤ ε := by
  obtain ⟨M,hM,δ,hd,hg⟩ := local_bound ha hl
  let C := 2 * |κ| * (4*M+2)
  have hC : 0 ≤ C := by unfold C; positivity
  let η := ε / (C+1)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [self_mem_nhdsWithin,small_step hd s D,
    scaled_residual ha hl hp D hη,scaled_residual ha hk hq D hη,
    local_phase ha hl hp κ D hD η hη,local_phase ha hk hq κ D hD η hη]
    with h hh hm h1 h2 h3 h4 v hv r hr
  have hu := hp.unit h hh
  have hw := hq.unit h hh
  have hor := ho h hh
  have hxu : ‖plus p q h‖ = 1 := balanced_unit hu hw hor norm_one
  have hx : ‖propagator A κ s h v (plus p q h)‖ = 1 := by rw [propagator,Path.U_norm,hxu]
  have hy := mix_one hu hw hor (phasor_norm κ L v) (phasor_norm κ (K-L) v)
  have hg' : ‖propagator A κ s h v (plus p q h) -
      mix (p h) (q h) (phasor κ L v) (phasor κ L v * phasor κ (K-L) v)‖ ≤ 2*η := by
    rw [mix_factor]
    exact approximate_balanced _ (h3 _ hv) (h4 _ hv)
  have ht := current_bound κ (balanced_unit hu hw hor hr) hx hy (hg _ hh _ (hm _ hv)) hg'
    (mix_H (phasor_norm κ L v) (phasor_norm κ (K-L) v) (h1 _ hv) (h2 _ hv))
  rw [current_formula κ L K hu hw hor (phasor_norm _ _ _)] at ht
  rw [(scan_derivative A κ s (detector p q r) (plus p q) hh v).deriv]
  refine ht.trans (show C*η ≤ ε from ?_)
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
    hη.le).trans_eq (mul_div_cancel₀ _ (by positivity))

#print axioms small_step
#print axioms scaled_residual
#print axioms fringe_current

end ADM.Quantum.TorusAtlas.Clip.Short
