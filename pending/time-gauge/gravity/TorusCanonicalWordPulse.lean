import TorusCanonicalWordReach
/-! # Firing both rounded controls at arbitrary bounded strength -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index probeFactor)
open ADM.Slice.GraphFlux.ProperNormal.Horizon
open ADM.Slice.Pointer (Ports Gate)
open ADM.Slice.Block (join)
open Fock.Lift (Reserve)
open Pair.Sample (IsPOVM ev)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1000000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C h : ℝ} {P : Apparatus ρ w D}
  {N : ℝ → ℕ} {n m : ℕ} {b : Trial} {α : ℝ} {β : ScaleTT.Frame}
  {l v : Word}


theorem calibrated_source (hc : Calibrated P N b) (j : Bool) :
    Fires P N (source b j) := by cases j; exact hc.reference; exact hc.test

theorem rounding (hh : 0 < h) (W : Built P h n b) (j : Bool) (r : ℝ) (y : ↥neutral) :
    ‖command W j r y - (fire P (source b j) n h (strength b j r)).val y‖ ≤
      h * |strength b j r| * ‖y‖ := by
  cases j
  · exact precise_kick P h n hh W.second _ _
  exact precise_kick P h n hh W.first _ _

/-- The same rational approximation works for the whole bounded set of
strengths and either direction, with the actual common comparison map. -/
theorem firing (hc : Calibrated P N b) (hK : IsCompact K) (C : ℝ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ W : Built P h (N h) b,
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a, ∀ x ∈ K,
      ∀ j : Bool, ∀ r : ℝ, |r| ≤ C →
        ‖command W j r (compareAt P h β t x) -
          compareAt P h β t ((source b j).ideal (strength b j r) x)‖ < ε := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  have hz : Tendsto (fun h : ℝ => h * scale b C * |M|) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      ((show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 (0:ℝ)) from nhdsWithin_le_nhds).mul_const
        (scale b C)).mul_const |M|
  filter_upwards [self_mem_nhdsWithin,hz.eventually (gt_mem_nhds (half_pos he)),
    eventually_all.mpr (fun j : Bool => calibrated_source hc j (scale b C) hK (half_pos he))]
    with h hh hk hf W β hm t x hx j r hr
  have hp : 0 < h := hh
  have hδ := scale_bound b j hr
  have ha := rounding hp W j r (compareAt P h β t x)
  rw [LinearIsometry.norm_map] at ha
  have hb := ha.trans (mul_le_mul (mul_le_mul_of_nonneg_left hδ hp.le)
    ((hM x hx).trans (le_abs_self M)) (norm_nonneg x)
      (mul_nonneg hp.le ((abs_nonneg _).trans hδ)))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add (hb.trans_lt hk) (hf j β hm t x hx _ hδ)).trans_eq (add_halves _))

#print axioms calibrated_source
#print axioms rounding
#print axioms firing

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
