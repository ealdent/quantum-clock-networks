import TorusCanonicalKickSupport
import TorusCanonicalKickFixed

/-! # One fixed finite-support pulse for the nonlinear clock -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick.Infinite (neutral End)
open ADM.Slice (X kick kick_norm kick_unitary kick_intertwine)
open ADM.Slice.Tidal
open Smear (Profile)
open Fock.Bounded (meter_sa meter_uniform meterBound)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {s c a δ : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}

namespace Apparatus
variable (P : Apparatus ρ w D)

theorem fixed_meter_sa (N : ℕ) (p : Profile δ) (b : Slot) (y : X) (h : ℝ) :
    IsSelfAdjoint (P.fixed h (Fock.Bounded.meter N p b 0 y)).val := by
  rw [IsSelfAdjoint,P.fixed_star,(meter_sa N p b 0 y).star_eq]

/-- At each Planck scale this is a fixed unitary in the finite wave algebra.
It has no time argument and no matched frame argument. -/
def fixedKick (N : ℕ) (p : Profile δ) (b : Slot) (y : X) (h l : ℝ) : ↥instruments :=
  ⟨kick l (P.fixed h (Fock.Bounded.meter N p b 0 y)).val,mem_instruments.mpr
    ⟨_,Kick.supported (P.fixed_support h _) l,
      Kick.supported_star (P.fixed_support h _) (P.fixed_meter_sa N p b y h) l⟩⟩

theorem fixedKick_unitary (N : ℕ) (p : Profile δ) (b : Slot) (y : X) (h l : ℝ) :
    (P.fixedKick N p b y h l).val ∈ unitary End :=
  kick_unitary l (P.fixed_meter_sa N p b y h)

theorem fixedKick_support (N : ℕ) (p : Profile δ) (b : Slot) (y : X) (h l : ℝ) :
    Supported (D.sites (P.level h) ∪ Pair.band (P.band h)) (P.fixedKick N p b y h l).val :=
  Kick.supported (P.fixed_support h _) l

theorem fire_eq (N : ℕ) (p : Profile δ) (b : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) (l : ℝ) :
    P.measurement.fire N p b y h β t l =
      observe (clockU (atPlanck β h) ρ w t.val) (P.fixedKick N p b y h l).val :=
  (Kick.observe_kick (clockU (atPlanck β h) ρ w t.val)
    (P.fixed h (Fock.Bounded.meter N p b 0 y)).val l).symm

theorem fire_unitary (N : ℕ) (p : Profile δ) (b : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) (l : ℝ) :
    P.measurement.fire N p b y h β t l ∈ unitary End := by
  apply kick_unitary
  change IsSelfAdjoint (observe (clockU (atPlanck β h) ρ w t.val)
    (P.fixed h (Fock.Bounded.meter N p b 0 y)).val)
  rw [IsSelfAdjoint,← observe_star,(P.fixed_meter_sa N p b y h).star_eq]

#print axioms fixedKick_unitary
#print axioms fixedKick_support
#print axioms fire_eq
#print axioms fire_unitary
end Apparatus

end ADM.Quantum.Osgood.Quadratic.Canonical
