import TorusCanonicalPureEstimate

/-! # Uniform readout for all bounded observables at once -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c} {K : Set Fock.Space} {ε C : ℝ}
variable (ρ : TorusQuantum.Width) (w : Window u a)
variable (J : Reserve E)

namespace Apparatus
open Pair.Sample (ev IsPOVM)
variable {ρ w J} {D : Layout J} (P : Apparatus ρ w D)
variable {x y : Fock.Space} {B : Device}

theorem tested_ray (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ‖x‖ = 1 → ∀ t : Reading a,
        |ev (P.launched h β t x) (P.fixed h (rayOp (Fock.flow (elapsed s c t) x))).val
          - 1| < ε := by
  let M := |(-4/c)*Real.exp (-s)| * (1 + Real.exp a)
  let T := radiationTube M K
  have hc : IsCompact T := radiationTube_compact _ hK
  letI : CompactSpace ↥T := isCompact_iff_compactSpace.mp hc
  obtain ⟨R,hR⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  have hb (z : ↥T) : ‖rayOp z.val‖ ≤ R^2 :=
    (ray_norm _).trans (pow_le_pow_left₀ (norm_nonneg _) (hR z.val z.property) 2)
  have ht (v : Fock.Space) : Continuous (fun z : ↥T => rayOp z.val v) :=
    (ray_cont v).comp continuous_subtype_val
  filter_upwards [P.born_family (B:=fun z : ↥T => rayOp z.val) hb ht hK he]
    with h hh β hβ x hx hx1 t
  let y := Fock.flow (elapsed s c t) x
  have hy : ‖y‖ = 1 := (Fock.Line.flow_norm _ x).trans hx1
  have m := hh β hβ x hx t ⟨y,radiationTube_mem (elapsed_bound s c t.property) hx⟩
  change |ev (P.launched h β t x) (P.fixed h (rayOp y)).val - mean y (rayOp y)| < ε at m
  simp only [mean_ray,inner_self_eq_norm_sq_to_K,hy,map_one,one_pow,norm_one] at m
  exact m

theorem born_uniform (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ‖x‖ = 1 → ∀ t : Reading a, ∀ B : Device, ‖B‖ ≤ 1 →
        |ev (P.launched h β t x) (P.fixed h B).val - ideal s c t B x| < ε := by
  let d := min 1 (ε/3)
  have hd : 0 < d := lt_min one_pos (by positivity)
  have hbd : 2*d + d^2 ≤ ε := by
    have h1 : d ≤ 1 := min_le_left _ _
    have h2 : d ≤ ε/3 := min_le_right _ _
    nlinarith
  filter_upwards [P.tested_ray hK (pow_pos hd 2)] with h hh β hβ x hx hx1 t B hb
  let v := P.launched h β t x
  let φ : Device →ₗ[ℝ] ℝ := (ev v).comp ((P.fixedLinear h).restrictScalars ℝ)
  have hpos : ∀ B, (∀ z, 0 ≤ mean z B) → 0 ≤ φ B := fun _ hB =>
    P.fixed_positive h hB v
  have h1 : φ 1 ≤ 1 := by
    have hm := P.failure_positive h (P.launched h β t x)
    rw [failure,map_sub,Pair.Sample.ev_one,launched_norm,hx1,one_pow] at hm
    exact sub_nonneg.mp hm
  have hy : ‖Fock.flow (elapsed s c t) x‖ = 1 := (Fock.Line.flow_norm _ x).trans hx1
  exact (pure_bound φ hpos h1 hd hy (hh β hβ x hx hx1 t) hb).trans_le hbd

#print axioms tested_ray
#print axioms born_uniform

end Apparatus

end ADM.Quantum.Osgood.Quadratic.Canonical
