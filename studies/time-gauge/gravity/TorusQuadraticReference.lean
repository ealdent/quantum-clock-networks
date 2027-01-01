import TorusQuadraticRemove
import TorusQuadraticPhysical
import TorusQuadraticAdapt

/-! # Replacing the motion of the selected pairs by the exact oscillator propagator. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (AllMode neutral End Space)
open TorusUnitary (Path)
open TorusUnitary (Limit)
open AntiWick.Infinite (AllOcc)
open AntiWick.Infinite.Occupation (ParticleCap)
variable {a s c : ℝ} {u : Atlas s c}

variable (ρ : TorusQuantum.Width) (w : Window u a) (A : Finset Site)

/-- Retain the entire complementary clipped factor. On selected wave pairs
replace the motion by the exact unbounded evolution. -/
def hybrid (β : ScaleTT.Frame) (t : ℝ) : ↥neutral ≃ₗᵢ[ℂ] ↥neutral :=
  (physicalU s c A 0 t).trans (restU β ρ w A t)

theorem hybrid_apply (β : ScaleTT.Frame) (t : ℝ) (x : ↥neutral) :
    hybrid ρ w A β t x = restU β ρ w A t (physicalU s c A 0 t x) := rfl

theorem cancel {P : End} (hp : Supported A P) (β : ScaleTT.Frame) (t : ℝ) (x : ↥neutral) :
    pull (hybrid ρ w A β) P t t x = pull (physicalU s c A 0) P t t x := by
  apply (hybrid ρ w A β t).injective
  unfold pull
  rw [LinearIsometryEquiv.apply_symm_apply,hybrid_apply,hybrid_apply,
    LinearIsometryEquiv.apply_symm_apply,pass β ρ w A hp]

def hybridError (x : ↥neutral) (β : ScaleTT.Frame) (t : ℝ) : ℝ :=
  ‖clockU β ρ w t x - hybrid ρ w A β t x‖

theorem approximate (x : ↥neutral) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ t, |t| ≤ a → hybridError ρ w A x (atPlanck β h) t < ε := by
  filter_upwards [all_strong w ρ x (half_pos he),clip_uniform ρ w A x.val (half_pos he)]
    with h hh hc β hm t ht
  have hz := hc β hm 0 t (by rw [abs_zero];exact (abs_nonneg t).trans ht) ht
  let b := atPlanck β h
  have heq : ‖evolution b ρ w t x - hybrid ρ w A b t x‖ < ε/2 := by
    rw [split_evolution b ρ w A,hybrid_apply,← map_sub,LinearIsometryEquiv.norm_map]
    change ‖(localU b ρ w A t x).val - (physicalU s c A 0 t x).val‖ < _
    rw [physicalU_apply,localU,ambient_eq]
    exact hz
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (add_lt_add (hh β hm t ht) heq)).trans_eq
    (add_halves ε)
#print axioms hybrid_apply
#print axioms cancel
#print axioms approximate

end ADM.Quantum.Osgood.Quadratic
