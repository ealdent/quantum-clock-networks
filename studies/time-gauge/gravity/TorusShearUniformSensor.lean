import TorusShearUniformClock
import TorusShearUniformRecord

/-! # One physical gate and analyzer throughout the kick band -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open Fock (WaveMode)
open Fock.Lift (Reserve)
open Readout (pointer)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

variable {s c a T ε p h t d δ : ℝ} {u : Atlas s c} {j : Fin 5}
  {Γ : ℝ → ℝ → TorusAtlas.State} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {E : Fock.Lift.Scheme} {J : Reserve E} {R : ℕ} {w : Window u a}
  {K : Set Fock.Space} {M : ℕ → Marks}

namespace Counter
open Synthesis
open Regraph (Datum Mark Valid period)
variable {U : Datum} {b v : ℝ}
variable (r : Band u a j b d T ε v Γ)
  (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
  (ρ : TorusQuantum.Width) (J : Reserve E) (R : ℕ) (hm : Tendsto M atTop atTop)
  (g : Valid U) (m : Mark)

include r w hb β in
theorem Band.overlap (hK : IsCompact K) (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ p, b ≤ |p| → |p| ≤ d → ∀ x ∈ K, ‖x‖ = 1 →
      ‖⟪pre J R a ρ j p h x,pre J R a ρ j (-p) h x⟫_ℂ‖ ≤ δ := by
  have hT := (r.rays 0 (by simpa using r.radius.le)).duration
  have ht : |T| ≤ T := (abs_of_pos hT).le
  let η := (v*|T|)*δ / 2
  have hg := mul_pos r.speed (abs_pos.mpr hT.ne')
  have hη : 0 < η := half_pos (mul_pos hg hδ)
  filter_upwards [r.toFan.compact w hb β ρ J R hK hη] with h hh p hl hp x hx hx'
  let z := pointer u a (Γ p) j T
  let y := pointer u a (Γ (-p)) j T
  have hgap : v*|T| ≤ |z-y| :=
    (mul_le_mul_of_nonneg_right (r.lower p hl hp) (abs_nonneg _)).trans ((r.mirrored hl hp).gap T ht)
  have hz := Pair.Central.cross_bound (sampleAt_sa w β ρ j h T)
    (Commute.one_right _) (((pre J R a ρ j p h).norm_map x).trans hx')
    (((pre J R a ρ j (-p) h).norm_map x).trans hx') z y
  rw [ContinuousLinearMap.one_apply] at hz
  have hu : ‖(1:End)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    rw [ContinuousLinearMap.one_apply,one_mul]
  apply (mul_le_mul_iff_right₀ hg).mp
  refine (mul_le_mul_of_nonneg_right hgap (norm_nonneg _)).trans (hz.trans
    ((mul_le_of_le_one_left (by positivity) hu).trans ?_))
  exact (add_lt_add (hh p hp T ht x hx) (hh (-p) (by rwa [abs_neg]) T ht x hx)).le.trans_eq
    (add_halves _)

include r hb hm in
/-- All phases and both single-arm port probabilities. The common occupation
cutoff, simulation length, carrier and Planck range precede the hidden kick. -/
theorem Band.phases (hK : IsCompact K) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∀ᶠ L : Marks in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ p, b ≤ |p| → |p| ≤ d → ∀ t, |t| ≤ T → ∀ x ∈ K, ‖x‖ = 1 →
      let D := sensor J R M w β ρ j g m n k L h t
      let X := pre J R a ρ j p h x
      let Y := pre J R a ρ j (-p) h x
      Resolved D (optic j) X Y (pointer u a (Γ p) j t) (pointer u a (Γ (-p)) j t) δ ∧
      ‖⟪X,Y⟫_ℂ‖ ≤ δ := by
  let η := min (δ/100) (1/4)
  have he : 0 < η := by unfold η;positivity
  have hd : η ≤ δ/100 := min_le_left _ _
  have hm' : η < 1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  filter_upwards [r.toFan.records w hb β ρ J R hm g m hK he] with n hn
  filter_upwards [cheap (Synthesis.budget M (period m) n) 1 he] with k hk
  filter_upwards [hn] with L hL
  filter_upwards [hL,r.overlap (w:=w) (β:=β) (ρ:=ρ) (J:=J) (R:=R) hb hK he] with h hh ho p hl hp t ht x hx hx'
  obtain ⟨ha,ha'⟩ := hh p hp t ht x hx hx'
  obtain ⟨hb,hb'⟩ := hh (-p) (by rwa [abs_neg]) t ht x hx hx'
  have hC := controls_cost J R M w β ρ j (Regraph.quadrature g m) (period m) (-(1/4)) n L h t hk.1
  have hu := ((pre J R a ρ j p h).norm_map x).trans hx'
  have hv := ((pre J R a ρ j (-p) h).norm_map x).trans hx'
  have hc : Synthesis.budget M (period m) n/k < η :=
    lt_of_le_of_lt (le_abs_self _) (by simpa only [mul_one] using hk.2)
  have hxy := ho p hl hp x hx hx'
  refine ⟨?_,hxy.trans (by linarith only [hd,hδ])⟩
  refine resolved_of (mirror_unit j) (mirror_sq j)
    hC.unit hu hv ?_ ?_ (hxy.trans (show η ≤ 2*η by linarith only [he]))
    (by linarith only [hm']) (by linarith only [hd,hδ])
    ((hC.phase_vector hu ha').trans (by linarith only [hc]))
    ((hC.phase_vector hv hb').trans (by linarith only [hc])) ?_ ?_
  · rw [mirror_switch]
  · rw [mirror_switch,neg_neg]
  · have hq := ask_cost J R M w β ρ j (Regraph.quadrature g m) (period m) (-(1/4)) n L h t hk.1
      (pre J R a ρ j p h x)
    rw [hu,one_pow,mul_one] at hq
    exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (hq.trans_lt hc) ha).trans_le
      (by linarith only [hd,hδ]))
  · have hq := ask_cost J R M w β ρ j (Regraph.quadrature g m) (period m) (-(1/4)) n L h t hk.1
      (pre J R a ρ j (-p) h x)
    rw [hv,one_pow,mul_one] at hq
    exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (hq.trans_lt hc) hb).trans_le
      (by linarith only [hd,hδ]))

#print axioms Band.overlap
#print axioms Band.phases
end Counter
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
