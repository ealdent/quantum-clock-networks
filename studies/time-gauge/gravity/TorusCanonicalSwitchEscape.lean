import TorusCanonicalSwitchSignal
/-! # Weak orthogonality uniformly on any compact family of unit inputs -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Switch
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusRead (effect effect_apply effect_selfAdjoint effect_idempotent)
open Pair.Sample (ev IsPOVM)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 850000
set_option maxRecDepth 3200
variable {s c a t r h δ ε : ℝ} {u : Atlas s c} {β : ScaleTT.Frame}
  {ρ : TorusQuantum.Width} {w : Window u a}
  {b p x y : ↥neutral}

open Pair (Matched run timeMeter)
private theorem inner_control (U : ↥neutral ≃ₗᵢ[ℂ] ↥neutral)
    {x y u v : ↥neutral} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) :
    ‖⟪y,U x⟫_ℂ‖ ≤ ‖y-v‖ + ‖x-u‖ + ‖⟪v,U u⟫_ℂ‖ := by
  have he : ⟪y,U x⟫_ℂ = ⟪y-v,U x⟫_ℂ + ⟪v,U (x-u)⟫_ℂ + ⟪v,U u⟫_ℂ := by
    rw [inner_sub_left,map_sub,inner_sub_right]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
  exact add_le_add ((norm_inner_le_norm _ _).trans_eq (by rw [U.norm_map,hx,mul_one]))
    ((norm_inner_le_norm _ _).trans_eq (by rw [hv,U.norm_map,one_mul]))

theorem weak_compact (w : Window u a) (ρ : TorusQuantum.Width)
    {K : Set ↥neutral} (hk : IsCompact K) (hn : ∀ x ∈ K, ‖x‖ = 1)
    (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ x ∈ K, ∀ y ∈ K,
        ‖⟪y,run β ρ w x h t⟫_ℂ‖ < ε := by
  have he' : 0 < ε/3 := by positivity
  obtain ⟨S,hsub,hs,hcover⟩ := hk.finite_cover_balls he'
  have hevent : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ S, ∀ y ∈ S,
      ∀ β : ScaleTT.Frame, Matched s β → ∀ t : ℝ, δ ≤ |t| → |t| ≤ a →
        ‖⟪y,run β ρ w x h t⟫_ℂ‖ < ε/3 :=
    (eventually_all_finite hs).mpr fun x hx => (eventually_all_finite hs).mpr fun y hy =>
      weak_pair w ρ (hn _ (hsub hx)) (hn _ (hsub hy)) hd he'
  filter_upwards [hevent] with h hh β hm t ht hu x hx y hy
  obtain ⟨v,hv,hvy⟩ := Set.mem_iUnion₂.mp (hcover hy)
  obtain ⟨b,hb,hbx⟩ := Set.mem_iUnion₂.mp (hcover hx)
  rw [Metric.mem_ball,dist_eq_norm] at hvy hbx
  refine (inner_control (clockU (atPlanck β h) ρ w t) (u:=b) (y:=y)
    (hn _ hx) (hn _ (hsub hv))).trans_lt ?_
  have he₀ := hh b hb v hv β hm t ht hu
  unfold run at he₀
  linarith only [he₀,hvy,hbx]

#print axioms weak_compact

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
