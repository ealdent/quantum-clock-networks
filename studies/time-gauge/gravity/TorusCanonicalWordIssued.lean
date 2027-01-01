import TorusCanonicalWordGrowing
/-! # Uniformity over actual preparations, programs and word choices -/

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
open HJ.Flow (hubble)
variable {c₀ : ℝ} {V : R} {k : Spacelike V} {q : Menu c₀} {hc : 0 < hubble c₀}
  {Y : Finset ↥neutral} {M : ℝ → ℕ}

/-- A finite set of actual particle states, chosen before the comparison
    epoch, the programs, the two words and the precision target. -/
def shelf (P : Apparatus ρ w D) (hK : IsCompact K) (h : ℝ) : Finset ↥neutral :=
  if hp : 0 < h then (book P hp hK).choose else ∅

structure Issued (P : Apparatus ρ w D) (h : ℝ) (n m : ℕ)
    (hc : 0 < hubble c₀) (k : Spacelike V) (q : Menu c₀)
    (K : Set Fock.Space) (Y : Finset ↥neutral) (ε : ℝ) : Prop where
  pos : 0 < h
  small : h < ε/2
  entries : ∀ y ∈ Y, y ∈ particles ∧ ‖y‖ = 1
  cover : ∀ x ∈ K, ‖x‖ = 1 → ∃ y ∈ Y, ‖y - P.initial h x‖ ≤ h
  certify : ∀ t : ℝ, ∀ W : Built P h n (hypothesis hc k t q),
    ∀ β, Pair.Matched s β → ∀ τ : Reading a,
    ∀ x ∈ K, ‖x‖ = 1 → ∀ y ∈ Y, ‖y - P.initial h x‖ ≤ h →
    ∀ l v : Word, l.length ≤ m → v.length ≤ m → l.Bounded → v.Bounded →
      ∀ α : ℝ, Agrees W l v α β τ x y (ε/2)

/-- At this common scale, all epochs are allowed, including epochs varying
    with h. The length bound, unlike the epoch, must be observed. -/
theorem Capacity.issued (hC : Capacity P N M) (hM : Tendsto M (𝓝[>] 0) atTop)
    (hc : 0 < hubble c₀) (k : Spacelike V) (q : Menu c₀)
    (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      Issued P h (N h) (M h) hc k q K (shelf P hK h) ε := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos he)),
    in_budget hM hc k q,hC.joint hK (half_pos he)] with h hp hs hb hj
  have hh : 0 < h := hp
  unfold shelf
  rw [dif_pos hh]
  obtain ⟨en,co⟩ := (book P hh hK).choose_spec
  refine ⟨hh,hs,en,co,?_⟩
  intro t W β hm τ x hx hu y hy hd
  exact hj _ (hb t) W β hm τ x hx hu y (en _ hy).2 hd

/-- Both calibrated lab programs, and a guarantee for every allowed
    rounding of either one. Each loop phase is independent of the preparation. -/
structure Tested (P : Apparatus ρ w D) (h : ℝ) (n : ℕ)
    (hc : 0 < hubble c₀) (k : Spacelike V) (q : Menu c₀)
    (K : Set Fock.Space) (Y : Finset ↥neutral) (ε : ℝ) (t r : ℝ)
    (l v : Word) (α : ℝ) : Prop where
  target : Reliable hc k q t r l v α
  common : ∃ W : Built P h n (hypothesis hc k t q),
    ∃ Z : Built P h n (hypothesis hc k (t+r) q), W.B = Z.B
  measured : ∃ ζ ξ : ℂ, ‖ζ‖ = 1 ∧ ‖ξ‖ = 1 ∧
    ∀ x ∈ K, ‖x‖ = 1 → ∀ y ∈ Y, ‖y - P.initial h x‖ ≤ h →
    ∀ β, Pair.Matched s β → ∀ τ : Reading a,
      (∀ W : Built P h n (hypothesis hc k t q),
        Verdict W l v α true ζ (arrived ρ w h β τ y) ε) ∧
      (∀ Z : Built P h n (hypothesis hc k (t+r) q),
        Verdict Z l v α false ξ (arrived ρ w h β τ y) ε)

theorem Issued.test (hi : Issued P h n m hc k q K Y ε) {t r : ℝ}
    (hl : l.length ≤ m) (hv : v.length ≤ m) (hp : l.Bounded) (hd : v.Bounded)
    (ht : Reliable hc k q t r l v α) : Tested P h n hc k q K Y ε t r l v α := by
  have e : Exact (hypothesis hc k t q) l v α true := ht.1
  have f : Exact (hypothesis hc k (t+r) q) l v α false := ht.2
  obtain ⟨ζ,hζ,h₁⟩ := phase_exists e
  obtain ⟨ξ,hξ,h₂⟩ := phase_exists f
  have he : 0 < ε := by linarith only [hi.pos,hi.small]
  refine ⟨ht,common_reference P hi.pos n hc k q t (t+r),ζ,ξ,hζ,hξ,?_⟩
  intro x hx hu y hy hxy β hm τ
  constructor
  · intro W
    exact verdict (hi.certify t W β hm τ x hx hu y hy hxy l v hl hv hp hd α)
      hu hxy e hζ h₁ he hi.small
  intro W
  exact verdict (hi.certify (t+r) W β hm τ x hx hu y hy hxy l v hl hv hp hd α)
    hu hxy f hξ h₂ he hi.small

#print axioms Capacity.issued
#print axioms Issued.test

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
