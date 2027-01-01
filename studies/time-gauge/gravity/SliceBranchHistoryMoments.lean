import SliceBranchHistoryMixture
import SliceBranchHistoryWords

/-! # Branch mixture for the full complex moments of actual time-ordered words -/

noncomputable section
namespace ADM.Slice.Branch.History
open Filter Set
open scoped Topology InnerProductSpace
open Quantum Quantum.Motion
open Quantum.AntiWick.Infinite (neutral)
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.TorusAtlas (Atlas)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Osgood (Detector UniformZero packetState clockU atPlanck)
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1450000

variable {s c a p₁ p₂ T₁ T₂ ε₁ ε₂ D : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}
  {q₁ : Launch u a j p₁ T₁ ε₁ γ₁} {q₂ : Launch u a j p₂ T₂ ε₂ γ₂}

/-- The expectation of the product may be complex even though every
individual readout is self-adjoint. -/
def moment (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (ξ : ℝ → ↥neutral) (L : List Query) (h : ℝ) : ℂ :=
  ⟪ξ h,word β ρ w h L (ξ h)⟫_ℂ

variable (hs : Split q₁ q₂ D) (hd : 0 ≤ D)
  (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
  (ψ χ : ℝ → ↥neutral) (hψ : Localized (label β ρ γ₁ 0) ψ)
  (hχ : Localized (label β ρ γ₂ 0) χ) (hm : D ≤ min T₁ T₂)
  {S : Set Detector}
include hs hd w hb hψ hχ
include hm

/-- The same initial branch choice is used throughout the classical word.
This is uniform in bounded lengths, query times, orders and amplitudes. -/
theorem moments (hS : S.Finite) (hc : ∀ B ∈ S, Continuous B.value) (N : ℕ) :
    ∀ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z v : ℂ, ‖z‖^2 + ‖v‖^2 = 1 →
    ∀ L : List Query, L.length ≤ N → Admissible S D L →
      ‖moment β ρ w (prepare ψ χ z v) L h -
       (mix z v (classical β ρ γ₁ L) (classical β ρ γ₂ L):ℂ)‖ < δ := by
  intro δ hδ
  obtain ⟨C,hc₀,hC⟩ := bound hS
  have hc₁ : 0 < C := zero_lt_one.trans_le hc₀
  let M := C^N + C^N
  have hm₀ : 0 < M := by unfold M; positivity
  let ε := min (1/4) (δ / (4*M))
  have he : 0 < ε := lt_min (by norm_num) (by positivity)
  have he' : M * (2*ε) ≤ δ/2 := by
    have h : ε ≤ δ / (4*M) := min_le_right _ _
    linarith only [(le_div_iff₀ (show 0 < 4*M by positivity)).mp h]
  filter_upwards [initial hs hd w hb β ρ ψ χ hψ hχ he,
    words hs hd w hb β ρ ψ χ hψ hχ hm hS hc N (δ/2) (half_pos hδ)]
    with h hi hw z v hz L hn ha
  have hc₂ : |classical β ρ γ₁ L - classical β ρ γ₂ L| ≤ M :=
    (abs_sub _ _).trans (add_le_add (classical_bound β ρ hc₀ hC γ₁ hn ha)
      (classical_bound β ρ hc₀ hC γ₂ hn ha))
  have k := (mul_le_mul_of_nonneg_right hc₂ (show 0 ≤ 2*ε by positivity)).trans he'
  refine (mixture_bound (Sharp.is_projection a ρ j p₁ p₂ h) hi.1 hi.2.1 hz
      hi.2.2.1 hi.2.2.2 (show ε ≤ 1/4 from min_le_left _ _)
      (word β ρ w h L) (classical β ρ γ₁ L) (classical β ρ γ₂ L)).trans_lt ?_
  exact (add_lt_add_of_lt_of_le (hw z v L hn ha) k).trans_eq (add_halves δ)

theorem moment_limit {z v : ℂ} (hz : ‖z‖^2 + ‖v‖^2 = 1) (L : List Query)
    (hL : ∀ q ∈ L, Continuous q.1.value ∧ |q.2| ≤ D) :
    Tendsto (moment β ρ w (prepare ψ χ z v) L) (𝓝[>] 0)
      (𝓝 (mix z v (classical β ρ γ₁ L) (classical β ρ γ₂ L):ℂ)) := by
  classical
  let R : Finset Detector := (L.map Prod.fst).toFinset
  have hc : ∀ B ∈ (R : Set Detector), Continuous B.value := by
    intro B hB
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hB)
    exact (hL q hq).1
  have ha : Admissible R D L := fun q hq =>
    ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,hq,rfl⟩),(hL q hq).2⟩
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [moments hs hd w hb β ρ ψ χ hψ hχ hm R.finite_toSet hc L.length δ hδ]
    with h hh
  rw [dist_eq_norm]
  exact hh z v hz L le_rfl ha

/-- Permuting an actual product has vanishing action difference on the
prepared plane. This does not identify the operators on the full space. -/
theorem reorder (hS : S.Finite) (hc : ∀ B ∈ S, Continuous B.value) (N : ℕ) :
    ∀ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z v : ℂ, ∀ L R : List Query,
    L.length ≤ N → Admissible S D L → L.Perm R →
      ‖(word β ρ w h L - word β ρ w h R) (prepare ψ χ z v h)‖ < δ := by
  intro δ hδ
  filter_upwards [words hs hd w hb β ρ ψ χ hψ hχ hm hS hc N (δ/2) (half_pos hδ)]
    with h hh z v L R hn ha hp
  have hl := hh z v L hn ha
  have hr := hh z v R (hp.length_eq ▸ hn : R.length ≤ N)
    (fun q hq => ha q (hp.mem_iff.mpr hq))
  have he (γ : ℝ → TorusAtlas.State) : classical β ρ γ L = classical β ρ γ R :=
    (hp.map (value β ρ γ)).prod_eq
  rw [he γ₁,he γ₂] at hl
  rw [ContinuousLinearMap.sub_apply,← sub_sub_sub_cancel_right _ _
    (Tensor.diagonal (Sharp.projection a ρ j p₁ p₂ h)
      (classical β ρ γ₁ R) (classical β ρ γ₂ R) (prepare ψ χ z v h))]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add hl hr).trans_eq (add_halves δ))

#print axioms moments
#print axioms moment_limit
#print axioms reorder
end ADM.Slice.Branch.History
