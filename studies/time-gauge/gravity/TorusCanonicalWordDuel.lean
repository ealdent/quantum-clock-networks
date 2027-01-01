import TorusCanonicalWordVerdict
/-! # One family of physical launches for a programmed pair -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index probeFactor)
open ADM.Slice.GraphFlux.ProperNormal.Horizon
open ADM.Slice.Pointer (Ports Gate)
open ADM.Slice.Block (join)
open Fock.Lift (Reserve)
open Pair.Sample (IsPOVM ev)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1000000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C h : ℝ} {P : Apparatus ρ w D}
  {N : ℝ → ℕ} {n m : ℕ} {b : Trial} {α : ℝ} {β : ScaleTT.Frame}
  {l v : Word}


open TorusAtlas.Clip.Boundary (particles)

/-- The two table pairs are made for the two hypotheses. The two path
descriptions, reference phase, apparatus, number cap, and preparation
list are the same. Every permitted rounding works. -/
def Duel (P : Apparatus ρ w D) (N : ℝ → ℕ) (b₀ b₁ : Trial)
    (l v : Word) (α : ℝ) : Prop :=
  ∃ ζ ξ : ℂ, ‖ζ‖ = 1 ∧ ‖ξ‖ = 1 ∧
  ∀ K : Set Fock.Space, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      Nonempty (Built P h (N h) b₀) ∧ Nonempty (Built P h (N h) b₁) ∧
      ∃ Y : Finset ↥neutral, (∀ y ∈ Y, y ∈ particles ∧ ‖y‖ = 1) ∧
      ∀ x ∈ K, ‖x‖ = 1 → ∃ y ∈ Y, ‖y - P.initial h x‖ ≤ h ∧
        ∀ β, Pair.Matched s β → ∀ t : Reading a,
          (∀ W : Built P h (N h) b₀, Verdict W l v α true ζ (arrived ρ w h β t y) ε) ∧
          (∀ W : Built P h (N h) b₁, Verdict W l v α false ξ (arrived ρ w h β t y) ε)

/-- No shared compactness or common initial field between the hypotheses
is required, since both outcomes are uniform over the same compact set. -/
theorem duel {b₀ b₁ : Trial} (h₀ : Calibrated P N b₀) (h₁ : Calibrated P N b₁)
    (he : Exact b₀ l v α true) (hf : Exact b₁ l v α false) :
    Duel P N b₀ b₁ l v α := by
  obtain ⟨ζ,hz,hζ⟩ := phase_exists he
  obtain ⟨ξ,hr,hξ⟩ := phase_exists hf
  refine ⟨ζ,ξ,hz,hr,?_⟩
  intro K hK ε hε
  let m := max l.length v.length
  let C := max (peak l) (peak v)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hε)),
    joint h₀ hK m C (half_pos hε),joint h₁ hK m C (half_pos hε)]
      with h hh hδ hs ht
  have hp : 0 < h := hh
  obtain ⟨Y,hY,hy⟩ := book P hp hK
  refine ⟨built P hp _ _,built P hp _ _,Y,hY,?_⟩
  intro x hx hu
  obtain ⟨y,h₁,h₂⟩ := hy x hx hu
  refine ⟨y,h₁,h₂,?_⟩
  intro β hm t
  constructor
  · intro W
    exact verdict (hs W β hm t x hx hu y (hY _ h₁).2 h₂ l v
      (le_max_left _ _) (le_max_right _ _) (le_max_left _ _) (le_max_right _ _) α)
      hu h₂ he hz hζ hε hδ
  intro W
  exact verdict (ht W β hm t x hx hu y (hY _ h₁).2 h₂ l v
    (le_max_left _ _) (le_max_right _ _) (le_max_left _ _) (le_max_right _ _) α)
    hu h₂ hf hr hξ hε hδ

open HJ.Flow (hubble)
variable {c₀ : ℝ} {V : R}

/-- The expansion parameter c₀ of the tested graph is independent of the
    carrier c. Neither t nor c₀ is the system's internal comparison reading. -/
def hypothesis (hc : 0 < hubble c₀) (k : Spacelike V) (t : ℝ) (q : Menu c₀) : Trial :=
  Trial.ofGraph (final_space hc t q) k q.val.port (q.val.target c₀ (ADM.Slice.GraphFlux.conformal c₀ (ADM.Slice.GraphFlux.flat t))).2

theorem pair_hypothesis (hc : 0 < hubble c₀) (k : Spacelike V) (t : ℝ) (q : Menu c₀) :
    pair (hypothesis hc k t q) = clockPair hc k t q := rfl

theorem reliable_duel (hcal : ∀ b : Trial, Calibrated P N b)
    {hc : 0 < hubble c₀} {k : Spacelike V} {q : Menu c₀} {t r : ℝ}
    (he : Reliable hc k q t r l v α) :
    Duel P N (hypothesis hc k t q) (hypothesis hc k (t+r) q) l v α :=
  duel (hcal _) (hcal _) he.1 he.2

#print axioms duel
#print axioms pair_hypothesis
#print axioms reliable_duel

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
