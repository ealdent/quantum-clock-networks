import TorusCanonicalSurfaceContrast

/-! # Physical separation with two rational programs and one finite launch book -/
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
variable {P : Apparatus ρ w D} {N : ℝ → ℕ} {b d : Trial}
variable {x y : Fock.Space} {r v : ℝ} {h : ℝ} {n : ℕ}

/-- A finite setting chosen from just the graph and reference arrays. -/
structure Built (P : Apparatus ρ w D) (h : ℝ) (n : ℕ) (b : Trial) where
  A : Rationals P h
  B : Rationals P h
  first : ∀ k, ‖values P h A k - load P h b.detector k‖ ≤ precision P h n
  second : ∀ k, ‖values P h B k - load P h b.standard k‖ ≤ precision P h n

theorem built (P : Apparatus ρ w D) (hh : 0 < h) (n : ℕ) (b : Trial) :
    Nonempty (Built P h n b) := by
  obtain ⟨A,hA⟩ := approximate P h n hh b.detector
  obtain ⟨B,hB⟩ := approximate P h n hh b.standard
  exact ⟨A,B,hA,hB⟩

def Built.play (W : Built P h n b) (r : ℝ)
    (β : ScaleTT.Frame) (t : Reading a) (z : ↥neutral) : ℝ :=
  run P h n (values P h W.A) (values P h W.B) r b.strength β t z

theorem Built.povm (W : Built P h n b) (r : ℝ) :
    Pair.Sample.IsPOVM (tablePOVM P h n (values P h W.A) (values P h W.B) r b.strength) :=
  table_povm _ _ _ _ _ _ _

/-- The same finite preparation works for both settings. The separation is
robust to any rounding within the stated resolution in the two signed tables. -/
theorem separate_finite (hb : Calibrated P N b) (hd : Calibrated P N d)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : b.prob x r ≠ d.prob y v)
    (hK : IsCompact K) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Nonempty (Built P h (N h) b) ∧ Nonempty (Built P h (N h) d) ∧
      ∃ Y : Finset ↥neutral, (∀ y ∈ Y, y ∈ particles ∧ ‖y‖ = 1) ∧
      ∀ z ∈ K, ‖z‖ = 1 → ∃ y₀ ∈ Y, ‖y₀-P.initial h z‖ ≤ h ∧
        ∀ (W : Built P h (N h) b) (Z : Built P h (N h) d),
        ∀ β γ : ScaleTT.Frame, Pair.Matched s β → Pair.Matched s γ →
        ∀ t u : Reading a,
        |b.prob x r - d.prob y v| / 2 < |W.play r β t y₀ - Z.play v γ u y₀| := by
  have he : 0 < |b.prob x r - d.prob y v| / 4 := by
    have hf := abs_pos.mpr (sub_ne_zero.mpr hne)
    positivity
  filter_upwards [self_mem_nhdsWithin,hb.robust |r| hK he,hd.robust |v| hK he]
    with h hh hf hg
  have hp : 0 < h := hh
  obtain ⟨Y,hY,hclose⟩ := book P hp hK
  refine ⟨built P hp _ _,built P hp _ _,Y,hY,?_⟩
  intro z hz hu
  obtain ⟨y₀,hy₀,h₀⟩ := hclose z hz hu
  refine ⟨y₀,hy₀,h₀,?_⟩
  intro W Z β γ hm hn t u
  refine spread ?_ ?_
  · conv_lhs => arg 1; arg 2; rw [b.independent r hx hu]
    exact hf _ _ W.first W.second z hz hu y₀ (hY y₀ hy₀).2 h₀ β hm t r le_rfl
  · conv_lhs => arg 1; arg 2; rw [d.independent v hy hu]
    exact hg _ _ Z.first Z.second z hz hu y₀ (hY y₀ hy₀).2 h₀ γ hn u v le_rfl

#print axioms built
#print axioms Built.povm
#print axioms separate_finite
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
