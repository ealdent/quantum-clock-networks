import TorusGravitonEdgeQuietMass

/-! # Raw law and physical observables at classical resolution -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels)
open AntiWick.Infinite.Occupation (ModeBound)
open Sample (Hilbert)

set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a x t h C M ε η δ : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {N : ℕ}
  {y : Hilbert} {f : Labels → ℝ} {U : Set Labels}

/-- Even the input family, frame and two offsets may vary arbitrarily
with h. Only the small-h bounds enter the localization statement. -/
theorem quiet_localized (w : Window u a) (ρ : TorusQuantum.Width)
    (b : ℝ → ScaleTT.Frame) (X T : ℝ → ℝ) (Y : ℝ → Hilbert)
    (hy : ∀ h > 0, ‖Y h‖ = 1)
    (hb : ∀ᶠ h : ℝ in 𝓝[>] 0, Matched s (b h) ∧ |X h| ≤ a ∧ |T h| ≤ a ∧
      ∃ N, Affordable h N ∧ ∀ j, ModeBound (Y h).val j (N:ℝ)) :
    Packet.Localized 0 (fun h => travel (b h) ρ w h (X h) (Y h) (T h)) := by
  refine ⟨fun h hh => travel_unit _ _ _ _ _ _ (hy h hh),?_⟩
  intro U hU η hη
  obtain ⟨C,_,hc⟩ := quiet_controls w ρ hU
  filter_upwards [self_mem_nhdsWithin,hb,(quiet_limit C).eventually (gt_mem_nhds hη)]
    with h hh ha he
  obtain ⟨hm,hx,ht,N,hn,hN⟩ := ha
  exact (hc _ hm h hh N hn _ (hy h hh) hN _ _ hx ht).mono Subset.rfl (le_of_lt he)

/-- Uniform suppression in vector norm for a bounded anti-Wick probe.
Only continuity at the origin is needed. The full Fock space allows
noninvariant probes in this intermediate estimate. -/
theorem quiet_probe (w : Window u a) (ρ : TorusQuantum.Width)
    (P : Probe AllMode) (hp : ContinuousAt P.value 0) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ N : ℕ, Affordable h N → ∀ y : Hilbert, ‖y‖ = 1 →
      (∀ j, ModeBound y.val j (N:ℝ)) → ∀ x t : ℝ, |x| ≤ a → |t| ≤ a →
        let v := (travel β ρ w h x y t).val
        ‖(P.dilate (Real.sqrt h)).op v - (P.value 0:ℂ) • v‖ < ε := by
  let U := P.value ⁻¹' Metric.ball (P.value 0) (ε/2)
  have hU : U ∈ 𝓝 (0 : Labels) := hp (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨C,_,hc⟩ := quiet_bound w ρ hU
  let g (z : Labels) := |P.value z - P.value 0|^2
  have hg : Measurable g := (continuous_abs.measurable.comp
    (P.measurable.sub measurable_const)).pow_const 2
  let M := (P.cap + |P.value 0|)^2
  have hm (z) : |g z| ≤ M := by
    unfold g
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      (add_le_add (P.bounded z) le_rfl)) 2
  let G : Probe AllMode := ⟨g,hg,M,hm⟩
  have he : 0 < ε^2 - (ε/2)^2 := by nlinarith only [sq_pos_of_pos hε]
  filter_upwards [self_mem_nhdsWithin,(quiet_limit (M*C)).eventually (gt_mem_nhds he)]
    with h hh hs β hb N hn y hy hN x t hx ht
  let v := (travel β ρ w h x y t).val
  have hv : ‖v‖ ≤ 1 := (travel_unit β ρ w h x t hy).le
  have hsmall (z : Labels) (hz : Real.sqrt h • z ∈ U) :
      |(G.dilate (Real.sqrt h)).value z| ≤ (ε/2)^2 := by
    change abs (|P.value (Real.sqrt h • z) - P.value 0|^2) ≤ _
    rw [abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [← Real.dist_eq]
    exact (Metric.mem_ball.mp hz).le
  have bound := hc β hb h hh N hn y hy hN x t hx ht _ _ (sq_nonneg _) hsmall
  rw [← Probe.mean _ hv] at bound
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  refine ((P.dilate (Real.sqrt h)).centered (P.value 0) hv).trans_lt ?_
  exact (le_abs_self _).trans_lt (bound.trans_lt (lt_sub_iff_add_lt.mp hs))

/-- Every fixed physical detector with a classical value at zero acts
as that scalar on these states in the macroscopic limit. -/
theorem quiet_strong (w : Window u a) (ρ : TorusQuantum.Width)
    (P : Detector) (hp : ContinuousAt P.value 0) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ N : ℕ, Affordable h N → ∀ y : Hilbert, ‖y‖ = 1 →
      (∀ j, ModeBound y.val j (N:ℝ)) → ∀ x t : ℝ, |x| ≤ a → |t| ≤ a →
        let v := travel β ρ w h x y t
        ‖(P.dilate (Real.sqrt h)).act v - (P.value 0:ℂ) • v‖ < ε :=
  quiet_probe w ρ P.toProbe hp hε

/-- Full raw law, even for noninvariant bounded measurable functions
continuous only at zero. No continuity of the input family is required. -/
theorem quiet_husimi (w : Window u a) (ρ : TorusQuantum.Width)
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) (hp : ContinuousAt f 0) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ N : ℕ, Affordable h N → ∀ y : Hilbert, ‖y‖ = 1 →
      (∀ j, ModeBound y.val j (N:ℝ)) → ∀ x t : ℝ, |x| ≤ a → |t| ≤ a →
        |Packet.husimi (travel β ρ w h x y t) h f - f 0| < ε := by
  let P : Probe AllMode := ⟨f,hf,M,hb⟩
  filter_upwards [quiet_probe w ρ P hp hε] with h ht β hm N hn y hy hN x t hx ht'
  let v := travel β ρ w h x y t
  have hv : ‖v.val‖ = 1 := travel_unit β ρ w h x t hy
  have he : (Packet.husimi v h f:ℂ) = ⟪v.val,(P.dilate (Real.sqrt h)).op v.val⟫_ℂ :=
    (diagonal _ (P.dilate (Real.sqrt h)).measurable (P.dilate (Real.sqrt h)).bounded v.val).symm
  have hs := norm_inner_le_norm (𝕜:=ℂ) v.val
    ((P.dilate (Real.sqrt h)).op v.val - (f 0:ℂ) • v.val)
  rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hv,one_mul,
    RCLike.ofReal_one,one_pow,mul_one,← he,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] at hs
  exact hs.trans_lt (ht β hm N hn y hy hN x t hx ht')

#print axioms quiet_localized
#print axioms quiet_probe
#print axioms quiet_strong
#print axioms quiet_husimi

end ADM.Quantum.Osgood.Pair.Edge
