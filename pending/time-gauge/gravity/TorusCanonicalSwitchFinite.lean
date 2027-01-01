import TorusCanonicalSwitchEscape
/-! # A fixed finite-dimensional late projection necessarily loses a state -/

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

private theorem projection_bound {P : End} (hs : IsSelfAdjoint P) (hi : P * P = P)
    (he : 0 < ε) {v : ↥neutral}
    (hh : ∀ y ∈ LinearMap.range P.toLinearMap, ‖y‖ = 1 → ‖⟪y,v⟫_ℂ‖ < ε) : ‖P v‖ < ε := by
  by_cases hz : P v = 0
  · rwa [hz,norm_zero]
  have hp := norm_pos_iff.mpr hz
  let z := ((‖P v‖:ℂ)⁻¹) • P v
  have h1 : ‖z‖ = 1 := by
    unfold z
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,inv_mul_cancel₀ hp.ne']
  have hy : P z = z := by
    have hx : P (P v) = P v := congrArg (fun B : End => B v) hi
    unfold z
    rw [map_smul,hx]
  have h2 : P v = (‖P v‖:ℂ) • z := (smul_inv_smul₀
    (Complex.ofReal_ne_zero.mpr hp.ne') (P v)).symm
  have hi' : ⟪z,v⟫_ℂ = (‖P v‖:ℂ) := by
    have h0 : ⟪P z,v⟫_ℂ = ⟪z,P v⟫_ℂ := hs.isSymmetric z v
    rw [hy] at h0
    calc
      _ = ⟪z,(‖P v‖:ℂ) • z⟫_ℂ := h0.trans (congrArg (fun y => ⟪z,y⟫_ℂ) h2)
      _ = _ := by rw [inner_smul_right,inner_self_eq_norm_sq_to_K,h1];simp
  have he' := hh z ⟨z,hy⟩ h1
  rwa [hi',Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at he'

/-- Uniform collapse on the entire late sector for a fixed finite-rank
gravitational projection. A uniformly conditioned calibration must escape
this restriction. -/
theorem fixed (w : Window u a) (ρ : TorusQuantum.Width) {P : End}
    (hs : IsSelfAdjoint P) (hi : P * P = P)
    [FiniteDimensional ℂ (LinearMap.range P.toLinearMap)]
    (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ x : ↥neutral, P x = x → ‖x‖ = 1 →
      ‖splice P (clockU (atPlanck β h) ρ w t) x‖ < ε := by
  let M := LinearMap.range P.toLinearMap
  letI : FiniteDimensional ℂ M := by unfold M;infer_instance
  letI := FiniteDimensional.proper ℂ M
  let K : Set ↥neutral := (fun v : ↥M => v.val) '' Metric.sphere (0:↥M) 1
  have hk : IsCompact K := (isCompact_sphere (0:↥M) 1).image continuous_subtype_val
  have hk1 : ∀ z ∈ K, ‖z‖ = 1 := by
    rintro z ⟨v,hv,rfl⟩
    rw [Metric.mem_sphere,dist_zero_right] at hv
    exact hv
  have hm (z : ↥neutral) (hz : z ∈ M) (hn : ‖z‖ = 1) : z ∈ K := by
    refine ⟨⟨z,hz⟩,?_,rfl⟩
    rw [Metric.mem_sphere,dist_zero_right]
    exact hn
  filter_upwards [weak_compact w ρ hk hk1 hd he] with h hh β hb t ht hu x hx hn
  rw [splice_apply,hx,sub_self,zero_add]
  exact projection_bound hs hi he fun y hy hy1 =>
    hh β hb t ht hu x (hm x ⟨x,hx⟩ hn) y (hm y hy hy1)

#print axioms fixed

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
