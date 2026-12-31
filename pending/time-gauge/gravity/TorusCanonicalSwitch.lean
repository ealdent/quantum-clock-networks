import TorusCanonicalSwitchCausal
import TorusCanonicalSwitchStable
import TorusCanonicalSwitchSingle
import TorusCanonicalQuotientBase
/-! # Non-scalar gravitational clocks on a common nonlinear history -/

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

/-- A single fixed unit input defines one physical history per Planck parameter.
In the switched coordinates the same binary detector sees a component of
the input at the running scale and its orthogonal part at the launch scale.
The error is uniform on the full closed interval, even near launch. -/
theorem switched_signal (w : Window u a) (ρ : TorusQuantum.Width) (hx : ‖x‖ = 1)
    (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ t : ℝ, |t| ≤ a →
      let D := Pair.History.flow β ρ w h
      let z := Quotient.history β ρ w (fun _ => x) h
      |(⟪z,D.observable 0 (observe (clock β ρ w h t) (detector h 1)) z⟫_ℂ).re -
        (1 + Pair.Sample.signal t * ‖⟪vacuum,x⟫_ℂ‖^2)/2| < ε := by
  filter_upwards [switched_prob w ρ hx he] with h hh β hm t ht
  dsimp only
  rw [born,view_apply,Quotient.history,LinearIsometryEquiv.apply_symm_apply]
  exact hh β hm t ht

theorem switched_three (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h t : ℝ) :
    Pair.History.Physical (Pair.History.flow β ρ w h) 0
      (fun j => observe (clock β ρ w h t) (three h j)) :=
  physical _ _ (three_valid h)

private theorem three_gap (h : ℝ) (x y : ↥neutral) :
    gap (Pair.timeMeter h) x y =
      ∑ j : Fin 3, |ev x (three h j) - ev y (three h j)| := rfl

private theorem output_gap (w : Window u a) (ρ : TorusQuantum.Width)
    (β : ScaleTT.Frame) (h t r : ℝ) (x : ↥neutral) :
    let D := Pair.History.flow β ρ w h
    let z := Quotient.history β ρ w (fun _ => x) h
    gap (Pair.timeMeter h) (clock β ρ w h t x) (Pair.run β ρ w x h r) =
      ∑ j : Fin 3,
        |(⟪z,D.observable 0 (observe (clock β ρ w h t) (three h j)) z⟫_ℂ).re -
         (⟪z,D.observable r (three h j) z⟫_ℂ).re| := by
  intro D z
  rw [three_gap]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [born,view_apply,Pair.History.observable_inner]
  have hv : D.read 0 z = x := (D.read 0).apply_symm_apply x
  rw [hv,on_history,hv]
  rfl

/-- The three-outcome test on *one* class rules out every scalar reading.
The sum below is the ℓ¹ distance of two normalized physical laws. -/
theorem single_history (w : Window u a) (ρ : TorusQuantum.Width) (g : Fin 5)
    (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ r : ℝ, |r| ≤ a →
      let D := Pair.History.flow β ρ w h
      let z := Quotient.history β ρ w (fun _ => superposition g) h
      (δ/(8 * Real.cosh a ^ 2))^2 ≤ ∑ j : Fin 3,
        |(⟪z,D.observable 0 (observe (clock β ρ w h t) (three h j)) z⟫_ℂ).re -
         (⟪z,D.observable r (three h j) z⟫_ℂ).re| := by
  filter_upwards [single w ρ (superposition_unit g) (superposition_half g) hd]
    with h hh β hm t ht hu r hr
  exact (hh β hm t ht hu r hr).trans_eq (output_gap w ρ β h t r (superposition g))

#print axioms switched_signal
#print axioms switched_three
#print axioms single_history

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
