import TorusCanonicalWordSector
/-! # Uniform pulse limits and compact reach at fixed budgets -/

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


open ADM.Slice (kick kick_norm)
open Fock (embed)

private theorem cutoff_one (m : ℕ) (C : ℝ) (v : Fock.Space) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z : Box m, ∀ r : ℝ, |r| ≤ C →
      ‖kick r (boxField n z) v - boxIdeal z r v‖ < ε := by
  obtain ⟨x,hx⟩ := Fock.core_dense.exists_dist_lt v (show 0 < ε/4 by positivity)
  obtain ⟨k,hk⟩ := Fock.Bounded.has_cap x
  filter_upwards [sectors m k C ‖embed x‖ (half_pos he)] with n hn z r hr
  exact (Kick.gap_lip (kick_norm r (Fock.Bounded.B_sa n (box_sum z) (box_zero z)))
    (Fock.Pulse.U_norm (box_sum z) (box_zero z) r) v (embed x)).trans_lt (by
      have hl := hn r hr x hk le_rfl z
      unfold boxField boxIdeal at hl
      linarith only [hl,hx])

theorem cutoff_box (m : ℕ) (C : ℝ) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ K, ∀ z : Box m, ∀ r : ℝ, |r| ≤ C →
      ‖kick r (boxField n z) x - boxIdeal z r x‖ < ε := by
  obtain ⟨S,_,hS,hcov⟩ := hK.finite_cover_balls (show 0 < ε/4 by positivity)
  filter_upwards [(eventually_all_finite hS).mpr fun y _ => cutoff_one m C y (half_pos he)]
    with n hn x hx z r hr
  obtain ⟨y,hy,hd⟩ := mem_iUnion₂.mp (hcov hx)
  exact (Kick.gap_lip (kick_norm r (Fock.Bounded.B_sa n (box_sum z) (box_zero z)))
    (Fock.Pulse.U_norm (box_sum z) (box_zero z) r) x y).trans_lt (by
      have hl := hn y hy z r hr
      unfold boxField boxIdeal at hl
      linarith only [hl,_root_.Metric.mem_ball.mp hd])

theorem box_image (m : ℕ) (C : ℝ) (hK : IsCompact K) :
    ∃ Y : Set Fock.Space, IsCompact Y ∧
      ∀ x ∈ K, ∀ z : Box m, ∀ r : ℝ, |r| ≤ C → boxIdeal z r x ∈ Y := by
  let S := (Icc (-C) C ×ˢ (univ : Set (Box m))) ×ˢ K
  let f := fun p : (ℝ × Box m) × Fock.Space => boxIdeal p.1.2 p.1.1 p.2
  let g := fun (n : ℕ) (p : (ℝ × Box m) × Fock.Space) =>
    kick p.1.1 (boxField n p.1.2) p.2
  have hc (n : ℕ) : Continuous (g n) := by
    have hk : Continuous (fun p : ℝ × Box m => kick p.1 (boxField n p.2)) :=
      NormedSpace.exp_continuous.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).smul
          ((field_continuous n m).comp continuous_snd))
    exact (hk.comp continuous_fst).clm_apply continuous_snd
  have hu : TendstoUniformlyOn g f atTop S := by
    refine _root_.Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
    filter_upwards [cutoff_box m C hK he] with n hn p hp
    rw [dist_comm,dist_eq_norm]
    exact hn _ hp.2 _ _ (abs_le.mpr hp.1.1)
  have hs : IsCompact S := (isCompact_Icc.prod isCompact_univ).prod hK
  refine ⟨f '' S,hs.image_of_continuousOn (hu.continuousOn
    (Eventually.of_forall fun n => (hc n).continuousOn)),?_⟩
  exact fun x hx z r hr => ⟨((r,z),x),⟨⟨abs_le.mp hr,mem_univ _⟩,hx⟩,rfl⟩

#print axioms cutoff_box
#print axioms box_image

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
