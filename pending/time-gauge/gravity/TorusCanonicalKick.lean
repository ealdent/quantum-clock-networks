import TorusCanonicalKickWords
import TorusCanonicalKickInstall

/-! # One stationary nonlinear clock reproduces ordered unitary pulse experiments -/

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
variable {s c a ε C δ σ : ℝ} {K : Set Fock.Space} {Z : Set X}
namespace Measurement
variable (M : Measurement s c a)

/-- A common asymptotic scale for a countable laboratory. The alphabet and length
bound in each experiment are fixed independently of h. -/
theorem fire_program {d : ℕ → ℝ} (p : ∀ i, Profile (d i)) (b : ℕ → Slot) (hc : c ≠ 0) :
    ∃ N : ℝ → ℕ, Tendsto N (𝓝[>] (0:ℝ)) atTop ∧ (∀ i, M.Fires (p i) (b i) N) ∧
      ∀ (I : Finset ℕ) (C : ℝ) {Z : Set X} {K : Set Fock.Space} {ε : ℝ},
      IsCompact Z → IsCompact K → 0 < ε → ∀ n : ℕ,
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
        ∀ x ∈ K, ∀ L : List (Shot ℕ a), L.length ≤ n → allowed I C Z L →
          ‖M.fireWord p b (N h) h β L (M.state h x) - M.state h (freeWord p b s c L x)‖ < ε := by
  obtain ⟨N,hN,hs⟩ := M.fire_schedule p b hc
  exact ⟨N,hN,hs,fun I C _ _ _ hZ hK he n =>
    M.fire_words p b I C (fun i _ => hs i) hZ hK he n⟩

#print axioms fire_program
#print axioms fire_pair
#print axioms Fires.two

end Measurement

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Fock.Lift (Reserve)
namespace Apparatus
variable {E : Fock.Lift.Scheme} {u : Atlas s c} {ρ : TorusQuantum.Width}
  {w : Window u a} {J : Reserve E} {D : Layout J} (P : Apparatus ρ w D)
  {ι : Type} {d : ι → ℝ} (p : ∀ i, Profile (d i)) (b : ι → Slot)

theorem fireWord_eq (N : ℕ) (h : ℝ) (β : ScaleTT.Frame) (L : List (Measurement.Shot ι a)) :
    P.measurement.fireWord p b N h β L =
      (L.map (fun u => observe (clockU (atPlanck β h) ρ w u.time.val)
        (P.fixedKick N (p u.label) (b u.label) u.position h u.strength).val)).prod := by
  simp only [Measurement.fireWord,P.fire_eq]

theorem fireWord_unitary (N : ℕ) (h : ℝ) (β : ScaleTT.Frame) (L : List (Measurement.Shot ι a)) :
    P.measurement.fireWord p b N h β L ∈ unitary End := by
  induction L with
  | nil => exact (unitary End).one_mem
  | cons v L ih =>
    exact (unitary End).mul_mem
      (P.fire_unitary N (p v.label) (b v.label) v.position h β v.time v.strength) ih

#print axioms fixedKick_support
#print axioms fireWord_eq
#print axioms fireWord_unitary

end Apparatus

end ADM.Quantum.Osgood.Quadratic.Canonical
