import TorusCanonicalWordDuel
/-! # Two hypotheses and both restoring protocols -/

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


open HJ.Flow (hubble size)
variable {c₀ : ℝ} {V : R}

structure Implemented (P : Apparatus ρ w D) (N : ℝ → ℕ)
    (hc : 0 < hubble c₀) (k : Spacelike V) (q : Menu c₀)
    (t r : ℝ) (l v : Word) (α : ℝ) : Prop where
  ideal : Reliable hc k q t r l v α
  finite : Duel P N (hypothesis hc k t q) (hypothesis hc k (t+r) q) l v α

theorem late (hcal : ∀ b : Trial, Calibrated P N b) (hc : 0 < hubble c₀) (k : Spacelike V) :
    ∃ s : Menu c₀, ∀ᶠ t in atTop, ∀ u > 0, ∀ m : ℕ,
      (π * size c₀ t ≤ 2 * ADM.Slice.GraphFlux.ProperNormal.Horizon.sensitivity * m^2 * lag c₀ u →
        ∃ w v : Word, ∃ a : ℝ, Closed w v ∧ w.length = 2*m ∧ v.length = 2*m ∧
          Implemented P N hc k s t u w v a) ∧
      (π * size c₀ t ≤ 4 * ADM.Slice.GraphFlux.ProperNormal.Horizon.sensitivity * m^2 * lag c₀ u →
        ∃ w v : Word, ∃ a : ℝ, Reversible w v (4*m) ∧ Implemented P N hc k s t u w v a) ∧
      (π * size c₀ t ≤ 16 * ADM.Slice.GraphFlux.ProperNormal.Horizon.sensitivity * m * lag c₀ u →
        ∃ w v : Word, ∃ a : ℝ, Reversible w v (8*m+4) ∧ w.confined 1 ∧ v.confined 1 ∧
          Implemented P N hc k s t u w v a) := by
  obtain ⟨q,hq⟩ := coherent_upper hc k
  refine ⟨q,?_⟩
  filter_upwards [hq] with t ht r hr m
  obtain ⟨h₁,h₂,h₃⟩ := ht r hr m
  refine ⟨?_,?_,?_⟩
  · intro hs
    obtain ⟨l,v,α,hl,hv,hw,he⟩ := h₁ hs
    exact ⟨l,v,α,hl,hv,hw,he,reliable_duel hcal he⟩
  · intro hs
    obtain ⟨l,v,α,hl,he⟩ := h₂ hs
    exact ⟨l,v,α,hl,he,reliable_duel hcal he⟩
  intro hs
  obtain ⟨l,v,α,hl,hv,hw,he⟩ := h₃ hs
  exact ⟨l,v,α,hl,hv,hw,he,reliable_duel hcal he⟩

theorem share_table (P : Apparatus ρ w D) (hh : 0 < h) (n : ℕ) {b b' : Trial}
    (he : b.standard = b'.standard) :
    ∃ W : Built P h n b, ∃ Z : Built P h n b', W.B = Z.B := by
  obtain ⟨W⟩ := built P hh n b
  obtain ⟨Z⟩ := built P hh n b'
  have hs := W.second
  rw [he] at hs
  let Z' : Built P h n b' := ⟨Z.A,W.B,Z.first,hs⟩
  exact ⟨W,Z',rfl⟩

theorem common_reference (P : Apparatus ρ w D) (hh : 0 < h) (n : ℕ)
    (hc : 0 < hubble c₀) (k : Spacelike V) (q : Menu c₀) (t r : ℝ) :
    ∃ W : Built P h n (hypothesis hc k t q),
      ∃ Z : Built P h n (hypothesis hc k r q), W.B = Z.B := by
  have he : (hypothesis hc k t q).standard = (hypothesis hc k r q).standard := by
    simp only [Trial.standard,hypothesis,Trial.ofGraph]
  exact share_table P hh n he

#print axioms late
#print axioms share_table
#print axioms common_reference

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
