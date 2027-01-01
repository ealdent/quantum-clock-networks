import TorusCanonicalShearGateSample

/-! # Uniform gravitational response on arbitrary compact radiative inputs -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
open ADM.Slice (kick kick_unitary kick_intertwine)
open ADM.Slice.GroupLaw (kick_zero kick_add)
open ADM.Gowdy.Weyl (phase phase_zero phase_norm phase_add phase_star)
open Causal (gate arm apply_norm order_povm controlled controlled_apply)
open Successive (Complete fork fork_complete)
variable {i : Site} {U V G : End}

open AntiWick.Infinite (vacuum vacuum_unit)
open ADM.Slice.Pointer (Gate)
open Pair.Sample (ev)
open Readout (meter pointer)
variable {s c a T ε p h t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
  {j : Fin 5} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {p₁ p₂ T₁ T₂ ε₁ ε₂ : ℝ}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}

open ADM.Slice.Kick (pulse pulse_norm pulse_unitary pulse_eq_kick)
open ADM.Slice.Tidal
open Fock (WaveMode)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {w : Window u a}
  {K : Set Fock.Space} {δ C : ℝ}


theorem basis_to_compact (B : ℝ → ℝ → Fock.Space →L[ℂ] ↥neutral)
    (hB : ∀ h t, |t| ≤ T → ∀ x, ‖B h t x‖ ≤ 2*‖x‖)
    (hμ : ∀ μ : Multiset WaveMode, ∀ η : ℝ, 0 < η →
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T → ‖B h t (waveBasis μ)‖ < η)
    (hK : IsCompact K) (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T → ∀ x ∈ K, ‖B h t x‖ < δ := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : Fock.Space => x) K)
  obtain ⟨L,hL⟩ := (carrierCut_compact hK (show 0 < δ / 4 by positivity)).exists
  let η := δ / (2*((L.card:ℝ)+1)*(|M|+1))
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [(eventually_all_finite L.finite_toSet).mpr (fun μ _ => hμ μ η hη)]
    with h hu t ht x hx
  have h₁ := hB h t ht (x - carrierCut L x)
  rw [map_sub,norm_sub_rev x] at h₁
  have h₂ : ‖B h t (carrierCut L x)‖ ≤ (L.card:ℝ) * ((|M|+1)*η) := by
    rw [carrierCut_apply,map_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun μ hm => ?_
    rw [map_smul,norm_smul]
    refine mul_le_mul ?_ (hu μ hm t ht).le (norm_nonneg _) (by positivity)
    refine (norm_inner_le_norm _ _).trans ?_
    rw [waveBasis.orthonormal.norm_eq_one μ,one_mul]
    exact (hM x hx).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have h₃ : 2*((L.card:ℝ)+1)*(|M|+1)*η = δ := mul_div_cancel₀ _ (by positivity)
  linarith only [norm_le_norm_sub_add (B h t x) (B h t (carrierCut L x)),
    h₁,h₂,h₃,hL x hx,show 0 < (|M|+1)*η by positivity]

theorem sampleAt_compact (q : Launch u a j p T ε γ) (w : Window u a)
    (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (J : Reserve E) (R : ℕ) (hK : IsCompact K) (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T → ∀ x ∈ K,
      ‖sampleAt w β ρ j h t (pre J R a ρ j p h x) -
        (pointer u a γ j t:ℂ) • pre J R a ρ j p h x‖ < δ := by
  let D (h : ℝ) := pre J R a ρ j p h
  let B (h t : ℝ) := (sampleAt w β ρ j h t).comp (D h).toContinuousLinearMap -
    (pointer u a γ j t:ℂ) • (D h).toContinuousLinearMap
  refine basis_to_compact B ?_ (fun μ _ => sampleAt_basis q w hb β ρ J R μ) hK hδ
  intro h t ht x
  change ‖sampleAt w β ρ j h t (D h x) - (pointer u a γ j t : ℂ) • D h x‖ ≤ _
  have hr : ‖(pointer u a γ j t:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (ADM.Slice.Branch.pointer_bound q w ht).trans (by norm_num)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]
  have he := add_le_add ((sampleAt w β ρ j h t).le_of_opNorm_le
    (sampleAt_norm w β ρ j h t) (D h x)) (mul_le_mul_of_nonneg_right hr (norm_nonneg (D h x)))
  exact he.trans_eq (by rw [(D h).norm_map];ring)

#print axioms sampleAt_compact
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
