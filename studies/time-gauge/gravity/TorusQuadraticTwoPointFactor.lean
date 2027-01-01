import TorusQuadraticTwoPointStrong

/-! # Exact cancellation of unobserved slots between two readings -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.TwoPoint
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral Space End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Noise (meter)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L r p : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S A : Finset Site} {l : ℝ}
  {x : ↥neutral}


open TorusUnitary (Path)
variable (ρ : TorusQuantum.Width) (w : Window u a) (A : Finset Site)

theorem path_between (D : Path ↥neutral) (κ r t : ℝ) (x : ↥neutral) :
    between (D.evolve κ 0) r t x = D.evolve κ r t x := by
  rw [between_apply,Path.evolve_symm,Path.cocycle]

theorem split (β : ScaleTT.Frame) (r t : ℝ) (x : ↥neutral) :
    between (evolution β ρ w) r t x =
      between (restU β ρ w A) r t (between (localU β ρ w A) r t x) := by
  unfold evolution restU localU
  simp only [path_between]
  exact Path.split_evolve (C := (oscillator_regular β ρ w).path)
    (A := (bystander_regular β ρ w A).path) (B := (active_regular β ρ w A 0).path)
    (oscillator_split_act β ρ w A) (bystander_active_commute_act β ρ w A) _ _ _ x

theorem pass_between {P : End} (hp : Supported A P) (β : ScaleTT.Frame)
    (r t : ℝ) (x : ↥neutral) :
    between (restU β ρ w A) r t (P x) = P (between (restU β ρ w A) r t x) := by
  have hs : (restU β ρ w A r).symm (P x) = P ((restU β ρ w A r).symm x) := by
    apply (restU β ρ w A r).injective
    rw [pass β ρ w A hp,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
  rw [between_apply,between_apply,hs,pass β ρ w A hp]

/-- Only the active slots use the exact, untruncated finite-mode propagator.
The other slots keep the full clipped oscillator dynamics. -/
def hybrid (β : ScaleTT.Frame) (r t : ℝ) : ↥neutral ≃ₗᵢ[ℂ] ↥neutral :=
  (physicalU s c A r t).trans (between (restU β ρ w A) r t)

theorem hybrid_apply (β : ScaleTT.Frame) (r t : ℝ) (x : ↥neutral) :
    hybrid ρ w A β r t x = between (restU β ρ w A) r t (physicalU s c A r t x) := rfl

theorem cancel {P : End} (hp : Supported A P) (β : ScaleTT.Frame) (r t : ℝ) (x : ↥neutral) :
    pull (hybrid ρ w A β r) P t t x = transport s c A r t P x := by
  rw [transport_pull]
  apply (hybrid ρ w A β r t).injective
  unfold pull
  rw [LinearIsometryEquiv.apply_symm_apply,hybrid_apply,hybrid_apply,
    LinearIsometryEquiv.apply_symm_apply,pass_between ρ w A hp]

def hybridError (x : ↥neutral) (β : ScaleTT.Frame) (r t : ℝ) : ℝ :=
  ‖between (clockU β ρ w) r t x - hybrid ρ w A β r t x‖

theorem approximate (x : ↥neutral) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ r t, |r| ≤ a → |t| ≤ a → hybridError ρ w A x (atPlanck β h) r t < ε := by
  filter_upwards [all_strong w ρ x (half_pos he),clip_uniform ρ w A x.val (half_pos he)]
    with h hh hc β hm r t hr ht
  have hz := hc β hm r t hr ht
  let b := atPlanck β h
  have heq : ‖between (evolution b ρ w) r t x - hybrid ρ w A b r t x‖ < ε/2 := by
    rw [split ρ w A,hybrid_apply,← map_sub,LinearIsometryEquiv.norm_map]
    change ‖(between (localU b ρ w A) r t x).val - (physicalU s c A r t x).val‖ < _
    unfold localU
    rw [physicalU_apply,path_between,ambient_eq]
    exact hz
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    (add_lt_add (hh β hm r t hr ht) heq)).trans_eq (add_halves ε)

#print axioms split
#print axioms cancel
#print axioms approximate
end ADM.Quantum.Osgood.Quadratic.TwoPoint
