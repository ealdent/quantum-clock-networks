import TorusCanonicalSwitchHistory
import TorusCanonicalSwitchDistinct
import TorusCanonicalSwitchVacuum
/-! # The two-scale readings on the actual nonlinear physical quotient -/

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

open Pair (Matched)
open AntiWick.Infinite.Quadrature.Scale
variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h : ℝ)

theorem on_history (t : ℝ) (z : (Pair.History.flow β ρ w h).Reduced) :
    (Pair.History.flow β ρ w h).read t z =
      clockU (atPlanck β h) ρ w t ((Pair.History.flow β ρ w h).read 0 z) := by
  rw [← (Pair.History.flow β ρ w h).read_transport 0 t]
  change (TorusAtlas.Clip.continuum (atPlanck β h) ρ w).evolve
    (TorusAtlas.Clip.rate (atPlanck β h) c) (s+0) (s+t) ((Pair.History.flow β ρ w h).read 0 z) = _
  rw [add_zero]
  rfl

/-- Two rows at different scales of a single solution, unchanged in the
skew chart. Both are exact equalities of vectors. -/
theorem dual_rows {C : Chart ↥neutral}
    (hc : Calibrated (clockU (atPlanck β h) ρ w t) vacuum C)
    (z : (Pair.History.flow β ρ w h).Reduced) :
    let y := raw C.b C.p ((Pair.History.flow β ρ w h).read 0 z)
    effect C.p y = effect C.p ((Pair.History.flow β ρ w h).read t z) ∧
      (1 - effect C.p) y = (1 - effect C.p) ((Pair.History.flow β ρ w h).read 0 z) := by
  dsimp only
  rw [on_history β ρ w h t z]
  exact hc.branches _

theorem dual_born (C : Chart ↥neutral) (A : End) (z : (Pair.History.flow β ρ w h).Reduced) :
    let y := raw C.b C.p ((Pair.History.flow β ρ w h).read 0 z)
    ⟪y,C.metric (C.move A y)⟫_ℂ = ⟪z,(Pair.History.flow β ρ w h).observable 0 A z⟫_ℂ := by
  dsimp only
  rw [C.matrix,Pair.History.observable_inner]

/-- A family of ordinary Hilbert coordinates on the *same* physical space. -/
def switched (t : ℝ) : (Pair.History.flow β ρ w h).Reduced ≃ₗᵢ[ℂ] ↥neutral :=
  view (Pair.History.flow β ρ w h) (clock β ρ w h t)

theorem switched_launch (t : ℝ) :
    switched β ρ w h t (Pair.History.launch β ρ w h) = (Pair.History.flow β ρ w h).read t (Pair.History.launch β ρ w h) := by
  rw [switched,view_apply,Pair.History.read_launch β ρ w h t]
  unfold Pair.History.launch
  rw [LinearIsometryEquiv.apply_symm_apply,clock_vacuum]

theorem switched_late (t : ℝ) (z : (Pair.History.flow β ρ w h).Reduced) :
    effect (Pair.state β ρ w h t) (switched β ρ w h t z) =
      effect (Pair.state β ρ w h t) ((Pair.History.flow β ρ w h).read t z) := by
  rw [switched,view_apply,clock_late,on_history β ρ w h t z]
  rfl

theorem switched_continuous (z : (Pair.History.flow β ρ w h).Reduced) :
    ContinuousOn (fun t => switched β ρ w h t z) (Icc (-a) a) :=
  clock_continuous β ρ w h _

theorem switched_test (t : ℝ) :
    Pair.History.Physical (Pair.History.flow β ρ w h) 0 (fun i => observe (clock β ρ w h t)
      (detector h i)) := physical _ _ (detector_valid h)

def excited (g : Fin 5) : (Pair.History.flow β ρ w h).Reduced := ((Pair.History.flow β ρ w h).read 0).symm (atom g 1)

theorem excited_unit (g : Fin 5) : ‖excited β ρ w h g‖ = 1 :=
  (LinearIsometryEquiv.norm_map _ _).trans (atom_unit g 1)

def discrepancy (g : Fin 5) (t r : ℝ) :=
  let D := Pair.History.flow β ρ w h
  let Z := switched β ρ w h t
  let z := excited β ρ w h g
  let x := Pair.History.launch β ρ w h
  |probability h (Z x) - probability h (D.read r x)| +
    |probability h (Z z) - probability h (D.read r z)|

attribute [local irreducible] Pair.level Pair.timeMeter clock probability in
theorem distinct (g : Fin 5) (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ r : ℝ, |r| ≤ a →
      δ/(4 * Real.cosh a ^ 2) ≤ discrepancy β ρ w h g t r := by
  filter_upwards [no_scalar w ρ g hd] with h hh β hm t ht hu r hr
  unfold discrepancy
  dsimp only
  rw [on_history β ρ w h r,on_history β ρ w h r]
  simp only [switched,view_apply,excited,Pair.History.launch,LinearIsometryEquiv.apply_symm_apply]
  exact hh β hm t ht hu r hr

#print axioms on_history
#print axioms dual_rows
#print axioms dual_born
#print axioms switched_launch
#print axioms switched_late
#print axioms switched_continuous
#print axioms switched_test
#print axioms excited_unit
#print axioms distinct

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
