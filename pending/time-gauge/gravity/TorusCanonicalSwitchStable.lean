import TorusCanonicalSwitchFinite
import TorusCanonicalSwitchVacuum
import TorusCanonicalSwitchNeighborhood
/-! # A robust interval and the cost of keeping the raw readings in good condition -/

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

open Pair (Matched run)

theorem stable (w : Window u a) (ρ : TorusQuantum.Width) (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a →
      ∃ C : Chart ↥neutral, Calibrated (clockU (atPlanck β h) ρ w t) vacuum C ∧
        ∀ᶠ r in 𝓝 t, ∃ D : Chart ↥neutral, D.p = C.p ∧
          raw D.b D.p = splice (effect C.p) (clockU (atPlanck β h) ρ w r) ∧
          ‖undo D.b D.p‖ ≤ 41 ∧ 4/3 < ‖raw D.b D.p vacuum‖^2 := by
  filter_upwards [alternatives w ρ hd zero_lt_one] with h hh β hm t ht hu
  obtain ⟨C,hC⟩ := (hh β hm t ht hu).2
  refine ⟨C,hC,robust (U:=clockU (atPlanck β h) ρ w) (fun y => ?_) hC⟩
  let K := TorusAtlas.Clip.continuum (atPlanck β h) ρ w
  have hc := K.U_continuous (TorusAtlas.Clip.rate (atPlanck β h) c) s
  exact (hc.comp (continuous_const.add continuous_id)).clm_apply continuous_const

/-- All uniformly transverse rays (not only the explicit two candidates)
leave every compact subset as h decreases. -/
theorem escapes (w : Window u a) (ρ : TorusQuantum.Width) (hd : 0 < δ)
    (he : 0 < ε) {K : Set ↥neutral} (hk : IsCompact K) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ C : Chart ↥neutral,
      clockU (atPlanck β h) ρ w t C.b = C.p → ε ≤ ‖⟪C.b,C.p⟫_ℂ‖ → C.p ∉ K := by
  have hK : IsCompact (K ∩ {x | ‖x‖ = 1}) :=
    hk.inter_right (isClosed_eq continuous_norm continuous_const)
  filter_upwards [weak_compact w ρ hK (fun _ hx => hx.2) hd he] with
    h hh β hm t ht hu C hC hlo hp
  have hb := hh β hm t ht hu C.p ⟨hp,C.hp⟩ C.p ⟨hp,C.hp⟩
  unfold run at hb
  rw [← (clockU (atPlanck β h) ρ w t).inner_map_map C.b C.p,hC] at hlo
  exact hb.not_ge hlo

#print axioms stable
#print axioms escapes

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
