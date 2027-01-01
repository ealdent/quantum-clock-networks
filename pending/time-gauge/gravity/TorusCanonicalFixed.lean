import TorusCanonicalApparatus

/-! # Strong limit of the stationary neutral instrument -/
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

open Fock.Convention (convert convert_norm observation_family)
open Stationary (free)

namespace Apparatus
variable {ρ w J} {D : Layout J} (P : Apparatus ρ w D)
variable {T : Type} [TopologicalSpace T] [CompactSpace T] {B : T → Device}

theorem fixed_support (h : ℝ) (B : Device) :
    Supported (D.sites (P.level h) ∪ Pair.band (P.band h)) (P.fixed h B).val :=
  Stationary.detector_support w (P.encoded_support h B) _ _

def value (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) (B : Device) : End :=
  observe (clockU (atPlanck β h) ρ w t.val) (P.fixed h B).val

/-- Norm error for arbitrary prescribed radiative targets. -/
theorem value_bound (h : ℝ) (β : ScaleTT.Frame) (x y : Fock.Space)
    (t : Reading a) (B : Device) :
    ‖P.value h β t B (P.initial h x) - P.initial h y‖ ≤
      Stationary.bankGap ρ w J (P.level h) (D.labels (P.level h)) (D.sites (P.level h))
        β h (P.degree h) (P.band h) (Fock.Convention.V x) t (convert B) +
      ‖free s c (P.encoded h B) t (code J (P.level h) x) - code J (P.level h) y‖ := by
  let U := dial s c (D.sites (P.level h)) 0
  let Z := free s c (P.encoded h B) t
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U (Z (code J (P.level h) x))) _).trans ?_
  refine add_le_add le_rfl ?_
  change ‖U (Z (code J (P.level h) x)) - U (code J (P.level h) y)‖ ≤ _
  rw [← map_sub,U.norm_map]

theorem value_limit (hb : ∀ i, ‖B i‖ ≤ C) (hc : ∀ x, Continuous (fun i => B i x))
    (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ t : Reading a, ∀ i,
      ‖P.value h β t (B i) (P.initial h x) - P.initial h (radiation s c t (B i) x)‖ < ε := by
  filter_upwards [P.schedule.close_bound _ (hK.image Fock.Convention.V.continuous)
      C _ (half_pos he), P.pair.eventually (observation_family s c a J hb hc hK (half_pos he))]
    with h hh hR β hm x hx t i
  exact (P.value_bound h β x _ t _).trans_lt
    ((add_lt_add (hh β hm _ (mem_image_of_mem _ hx) t _
      ((convert_norm _).trans_le (hb i))) (hR x hx t t.property i)).trans_eq (add_halves _))

def measurement : Measurement s c a where
  prepare := P.initial
  sample := P.value
  controlled := Eventually.of_forall fun h β t B =>
    ⟨(observe_norm ..).trans_le (P.fixed_norm h B),by
      unfold value
      rw [←observe_star,P.fixed_star]⟩
  limit := fun hb hc hK he => P.value_limit hb hc hK he

#print axioms fixed_support
#print axioms value_bound
#print axioms value_limit

end Apparatus

end ADM.Quantum.Osgood.Quadratic.Canonical
