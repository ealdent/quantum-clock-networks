import TorusCanonicalShearGateSigned
/-! # The response estimate requires a trajectory, not a choice of clock orientation -/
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

namespace Counter
open TorusAtlas.Homogeneous (datum datum_eq datum_zero datum_pure local_trajectory initialSpeed
  reading_exact)
open AntiWick.Infinite.Packet (Localized Shear.label)
open ADM.Slice.Kick (packet_start seat_localized pulse_close error_limit)

open Regraph (Datum Mark Valid quadrature period measure compare quadrature_phase quadrature_yes)
variable {M : ℕ → Marks} {U : Datum}

theorem Ray.compact (q : Ray u a j p T ε γ) (w : Window u a)
    (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (J : Reserve E) (R : ℕ) (hK : IsCompact K) (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T → ∀ x ∈ K,
      ‖sampleAt w β ρ j h t (pre J R a ρ j p h x) -
        (pointer u a γ j t:ℂ) • pre J R a ρ j p h x‖ < δ := by
  let D (h : ℝ) := pre J R a ρ j p h
  let B (h t : ℝ) := (sampleAt w β ρ j h t).comp (D h).toContinuousLinearMap -
    (pointer u a γ j t:ℂ) • (D h).toContinuousLinearMap
  refine basis_to_compact B ?_ (fun μ _ => one_ray q w hb β ρ J R μ) hK hδ
  intro h t ht x
  change ‖sampleAt w β ρ j h t (D h x) - (pointer u a γ j t : ℂ) • D h x‖ ≤ _
  have hr : ‖(pointer u a γ j t:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (q.bound w ht).trans (by norm_num)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]
  have he := add_le_add ((sampleAt w β ρ j h t).le_of_opNorm_le
    (sampleAt_norm w β ρ j h t) (D h x)) (mul_le_mul_of_nonneg_right hr (norm_nonneg (D h x)))
  exact he.trans_eq (by rw [(D h).norm_map];ring)


theorem Ray.response (q : Ray u a j p T ε γ) (w : Window u a)
    (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (J : Reserve E) (R : ℕ) :
    Response J R a ρ j p T (sampleAt w β ρ j) (pointer u a γ j) where
  sa := sampleAt_sa w β ρ j
  bound := sampleAt_norm w β ρ j
  range _ ht := (q.bound w ht).trans (by norm_num)
  tracks := q.compact w hb β ρ J R


theorem Ray.track (q : Ray u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (J : Reserve E) (R : ℕ)
    (hm : Tendsto M atTop atTop) (g : Valid U) (m : Mark)
    (hK : IsCompact K) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : Marks in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ t : ℝ, |t| ≤ T → ∀ x ∈ K, ‖x‖ = 1 →
      let d := pointer u a γ j t
      let v := pre J R a ρ j p h x
      |ev v (measure J R M w β ρ j g m n L h t 1) - Regraph.response d| < δ ∧
      ‖Regraph.compare J R M w β ρ j g m n L h t v - phase (-Real.sin d) • v‖ < δ := by
  have f := (q.response w hb β ρ J R).time hm (Regraph.quadrature g m) (period m) (-(1/4))
  filter_upwards [f.yes hK hδ,f.loop hK hδ] with n h₁ h₂
  filter_upwards [h₁,h₂] with L h₃ h₄
  filter_upwards [h₃,h₄] with h hh hk t ht x hx hx'
  have hq := hh t ht x hx
  have hl := hk t ht x hx
  rw [quadrature_phase] at hl
  dsimp only
  rw [← quadrature_yes g m _ hx']
  exact ⟨hq,hl⟩



#print axioms Ray.response
#print axioms Ray.track
end Counter
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
