import TorusCanonicalSurfaceBook

/-! # One finite programmed experiment for a prescribed menu of graph readings -/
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
open scoped Classical
variable {ι : Type} {P : Apparatus ρ w D} {N : ℝ → ℕ} {q : ι → Trial}

/-- At fixed h the input list is finite and each ket superposition uses finitely
many occupations. Two tables of rational complex amplitudes are selected per
menu item. Neither these settings nor the preparation use the unknown reading,
the matched frame or the strength chosen later. -/
theorem finite (hc : ∀ i, Calibrated P N (q i))
    (L : Finset ι) (C : ℝ) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ (A B : ↥L → Rationals P h) (Y : Finset ↥neutral),
      (∀ y ∈ Y, y ∈ particles ∧ ‖y‖ = 1) ∧
      (∀ i : L, ∀ r : ℝ, Pair.Sample.IsPOVM (tablePOVM P h (N h)
        (values P h (A i)) (values P h (B i)) r (q i.val).strength)) ∧
      ∀ x ∈ K, ‖x‖ = 1 → ∃ y ∈ Y, ‖y-P.initial h x‖ ≤ h ∧
        ∀ i : L, ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a,
        ∀ r : ℝ, |r| ≤ C →
        |run P h (N h) (values P h (A i)) (values P h (B i)) r (q i.val).strength β t y -
          chance (q i.val).admissible x (q i.val).index (q i.val).test.T
            (q i.val).test.F r| < ε := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_all_finset L).mpr fun i _ => (hc i).robust C hK he]
    with h hh hr
  have hp : 0 < h := hh
  choose A hA using fun i : L => approximate P h (N h) hp (q i.val).detector
  choose B hB using fun i : L => approximate P h (N h) hp (q i.val).standard
  obtain ⟨Y,hy,hclose⟩ := book P hp hK
  refine ⟨A,B,Y,hy,fun i r => table_povm _ _ _ _ _ _ _,?_⟩
  intro x hx hu
  obtain ⟨y,hY,hd⟩ := hclose x hx hu
  exact ⟨y,hY,hd,fun i => hr i.val i.property _ _ (hA i) (hB i) x hx hu y (hy y hY).2 hd⟩

#print axioms finite
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
