import TorusCanonicalSurfaceUnread

/-! # A programmed graph and reference experiment on the nonlinear quantum clock

The controls contain finite rational TT tables. The comparison uses the
actual finite apertures, compensated launch and matched physical evolution.
The tested graph is supplied as data, not inferred from the interacting metric.
-/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice (kick kick_unitary kick_norm)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index creator creator_sum creator_zero pulse
  pulse_norm inverseAt wave flipIndex probeFactor arm chance)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1500000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C : ℝ}


open TorusAtlas.Clip.Boundary (particles)
variable {ι : Type} {P : Apparatus ρ w D} {N : ℝ → ℕ} {q : ι → Trial}

/-- Simultaneous finite test. One reading-independent list of launches, two
rational tables per trial, and one fixed divisor per trial. The direct statistic
is a probability. The second is computed from probabilities after marginalizing
over the two first outcomes, and from independently measured baselines. -/
theorem comparison (hc : ∀ i, Calibrated P N (q i))
    (L : Finset ι) (C : ℝ) (hK : IsCompact K) :
    ∃ j : ι → ℕ, (∀ i, 0 < j i) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∃ (W : ∀ i : L, Built P h (N h) (q i.val)) (Y : Finset ↥neutral),
      (∀ y ∈ Y, y ∈ particles ∧ ‖y‖ = 1) ∧
      ∀ x ∈ K, ‖x‖ = 1 → ∃ y ∈ Y, ‖y-P.initial h x‖ ≤ h ∧
        ∀ i : L, ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a,
        ∀ r : ℝ, |r| ≤ C →
        |(W i).play r β t y - (q i.val).prob x r| < ε ∧
        1/2 < ‖((W i).back (j i.val) r β t y).prior‖ ∧
        |(W i).after (j i.val) r β t y - (q i.val).prob x r| < ε := by
  choose j hj hresp using fun i => (hc i).back_action C hK
  refine ⟨j,hj,?_⟩
  intro ε he
  filter_upwards [self_mem_nhdsWithin,
    (eventually_all_finset L).mpr fun i _ => (hc i).robust C hK he,
    (eventually_all_finset L).mpr fun i _ => (hresp i).recover (hj i) he]
      with h hh hr hg
  have hp : 0 < h := hh
  obtain ⟨Y,hY,hb⟩ := book P hp hK
  let W (i : L) := Classical.choice (built P hp (N h) (q i.val))
  refine ⟨W,Y,hY,?_⟩
  intro x hx hu
  obtain ⟨y,hy,hd⟩ := hb x hx hu
  refine ⟨y,hy,hd,?_⟩
  intro i β hm t r hv
  have hf := hg i.val i.property (W i) x hx hu y (hY _ hy).2 hd β hm t r hv
  exact ⟨hr i.val i.property _ _ (W i).first (W i).second x hx hu y
    (hY _ hy).2 hd β hm t r hv,hf.1,hf.2.2⟩

#print axioms physical
#print axioms program_eq
#print axioms table_povm
#print axioms Calibrated.outputs
#print axioms finite
#print axioms comparison
#print axioms Response.disturbance
#print axioms separate_finite
#print axioms separate_unread
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
