import TorusCanonicalWordCapacity
import TorusCanonicalWordFlat
/-! # Uniform finite calibration with slowly increasing word length -/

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


variable {M : ℝ → ℕ}

theorem Capacity.joint (hC : Capacity P N M) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ b, Fits (M h) 1 (M h) b → ∀ W : Built P h (N h) b,
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a, ∀ x ∈ K, ‖x‖ = 1 →
      ∀ y : ↥neutral, ‖y‖ = 1 → ‖y - P.initial h x‖ ≤ h →
      ∀ l v : Word, l.length ≤ M h → v.length ≤ M h → l.Bounded → v.Bounded →
      ∀ α : ℝ, Agrees W l v α β t x y ε := by
  obtain ⟨Y,hY,hy⟩ := sweep s c a hK
  filter_upwards [hC Y hY _ (half_pos (half_pos he)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos (half_pos he)))]
    with h hh hδ b hfit W β hm t x hx h₁ y h₂ hxy l v hl hv hp hq α
  have hh' := hh b hfit W β hm t _ (hy x hx t).1
  have hs (δ : Bool) :
      ‖port W l v α δ (arrived ρ w h β t y) -
          compareAt P h β t (result b l v α δ s c t x)‖ < ε/2 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (port W l v α δ (P.launched h β t x)) _).trans_lt ?_
    rw [← map_sub]
    have hd := port_norm W l v α δ (arrived ρ w h β t y - P.launched h β t x)
    rw [arrived_dist] at hd
    refine LT.lt.trans_eq ?_ (add_halves (ε/2))
    apply add_lt_add ((hd.trans hxy).trans_lt hδ)
    rw [← compare_input,port,result,output,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply,← Complex.coe_smul (1/2:ℝ),
      Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,map_smul,map_add]
    exact half_mix δ α (hh' l hl ((peak_le l).mpr hp)) (hh' v hv ((peak_le v).mpr hq))
  constructor
  · rw [circuit_eq]
    exact join_error (hs true) (hs false)
  intro i
  have ha := born_error ((port_norm W l v α (i == 0) _).trans_eq
    (arrived_unit ρ w h β t h₂))
    (((compareAt P h β t).norm_map _).le.trans
     ((result_le b l v α (i == 0) s c t x).trans_eq h₁)) (hs _)
  rw [LinearIsometry.norm_map] at ha
  rw [born]
  exact ha

theorem fits_mono {k j : ℕ} {L L' : ℝ} (hb : Fits k C L b)
    (hk : k ≤ j) (hl : L ≤ L') : Fits j C L' b :=
  ⟨fun i => inBox_mono (hb.1 i) hk,hb.2.trans hl⟩

open HJ.Flow (hubble)
variable {c₀ : ℝ} {V : R}

theorem in_budget (hM : Tendsto M (𝓝[>] 0) atTop)
    (hc : 0 < hubble c₀) (k : Spacelike V) (q : Menu c₀) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, Fits (M h) 1 (M h) (hypothesis hc k t q) := by
  obtain ⟨m,L,hl⟩ := hypothesis_box hc k q 1
  filter_upwards [hM.eventually (eventually_ge_atTop m),
    (tendsto_natCast_atTop_atTop.comp hM).eventually (eventually_ge_atTop L)] with h hh he t
  exact fits_mono (hl t) hh he

#print axioms Capacity.joint
#print axioms fits_mono
#print axioms in_budget

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
