import TorusCanonicalSwitchBinary
/-! # Two descriptions of measurements on one group-averaged state -/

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

open ADM.Gowdy.History (Dynamics tests)
open Pair.History (observable_inner)
open Pair.Sample (ev_eq)

variable (D : Dynamics ↥neutral) (V W Z : Physical)

/-- Change the coordinates of a fixed class of the history quotient. -/
def view : D.Reduced ≃ₗᵢ[ℂ] ↥neutral := (D.read 0).trans V

theorem view_apply (z : D.Reduced) : view D V z = V (D.read 0 z) := rfl

theorem view_invariant (ξ : tests ↥neutral) (r : ℝ) :
    view D V (D.classOf (D.act r ξ)) = view D V (D.classOf ξ) := by
  rw [D.classOf_act]

theorem view_average (ξ ψ : tests ↥neutral) :
    ⟪view D V (D.classOf ξ),view D V (D.classOf ψ)⟫_ℂ =
      ∫ d : ℝ, ⟪ξ.val,D.W d ψ.val⟫_ℂ := by
  rw [LinearIsometryEquiv.inner_map_map,D.averaged_inner]

def between : Physical := V.symm.trans W

theorem between_view (z : D.Reduced) : between V W (view D V z) = view D W z := by
  simp only [between,view_apply,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]

theorem between_comp (x : ↥neutral) :
    between W Z (between V W x) = between V Z x := by
  simp only [between,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]

theorem between_inverse (x : ↥neutral) : between W V (between V W x) = x := by
  rw [between_comp,between,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply]

/-- Hold a detector fixed in new coordinates. The induced old observable
is the pullback, with full descent and translation invariance. -/
theorem physical {n : ℕ} {E : Fin n → End} (hE : IsPOVM E) :
    Pair.History.Physical D 0 (fun i => observe V (E i)) :=
  Pair.History.physical D 0 (Stationary.observe_povm V hE)

theorem born (z : D.Reduced) (A : End) :
    (⟪z,D.observable 0 (observe V A) z⟫_ℂ).re = ev (view D V z) A := by
  rw [observable_inner,observe_apply,← V.inner_map_map,
    LinearIsometryEquiv.apply_symm_apply,view_apply,ev_eq]

/-- Alternatively carry the same physical operation into the new coordinates.
This preserves state change as well as probability. -/
def carry (A : End) := observe V.symm A

theorem carry_apply (x : ↥neutral) (A : End) : carry V A (V x) = V (A x) := by
  rw [carry,observe_apply,LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_symm]

theorem carry_view (z : D.Reduced) (A : End) :
    carry V A (view D V z) = view D V (D.observable 0 A z) := by
  rw [view_apply,view_apply,D.read_observable,carry_apply]

theorem carry_povm {n : ℕ} {E : Fin n → End} (hE : IsPOVM E) :
    IsPOVM (fun i => carry V (E i)) := Stationary.observe_povm _ hE

theorem carry_origin (A : End) : observe V (carry V A) = A := observe_inv _ _

theorem carry_born (z : D.Reduced) (A : End) :
    ev (view D V z) (carry V A) = (⟪z,D.observable 0 A z⟫_ℂ).re := by
  rw [← born,carry_origin]

theorem carry_comp (A : End) : carry (between V W) (carry V A) = carry W A := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := W.surjective x
  have hw (z : ↥neutral) : W z = between V W (V z) := by
    rw [between,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]
  rw [carry_apply W,hw y,carry_apply,carry_apply,← hw]

#print axioms view_apply
#print axioms view_invariant
#print axioms view_average
#print axioms between_view
#print axioms between_comp
#print axioms between_inverse
#print axioms physical
#print axioms born
#print axioms carry_apply
#print axioms carry_view
#print axioms carry_povm
#print axioms carry_origin
#print axioms carry_born
#print axioms carry_comp

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
