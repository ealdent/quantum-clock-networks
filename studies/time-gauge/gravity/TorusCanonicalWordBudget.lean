import TorusCanonicalWordIssued
/-! # Three explicit pulse resource bounds with uniform physical readout -/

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
local notation "κ₀" => ADM.Slice.GraphFlux.ProperNormal.Horizon.sensitivity
variable {M : ℝ → ℕ} {c₀ : ℝ} {V : R}

/-- Each inequality controls a different experiment. A vanishing bound on the
    joint output error is part of both reversible alternatives through Tested. -/
structure Options (P : Apparatus ρ w D) (h : ℝ) (n M : ℕ)
    (hc : 0 < hubble c₀) (k : Spacelike V) (q : Menu c₀)
    (K : Set Fock.Space) (Y : Finset ↥neutral) (ε : ℝ) (t r : ℝ) (m : ℕ) : Prop where
  ordinary : 2*m ≤ M → π * size c₀ t ≤ 2 * κ₀ * m^2 * lag c₀ r →
    ∃ l v : Word, ∃ α : ℝ, Closed l v ∧ l.length = 2*m ∧ v.length = 2*m ∧
      Tested P h n hc k q K Y ε t r l v α
  restoring : 4*m ≤ M → π * size c₀ t ≤ 4 * κ₀ * m^2 * lag c₀ r →
    ∃ l v : Word, ∃ α : ℝ, Reversible l v (4*m) ∧ Tested P h n hc k q K Y ε t r l v α
  confined : 8*m+4 ≤ M → π * size c₀ t ≤ 16 * κ₀ * m * lag c₀ r →
    ∃ l v : Word, ∃ α : ℝ, Reversible l v (8*m+4) ∧ l.confined 1 ∧ v.confined 1 ∧
      Tested P h n hc k q K Y ε t r l v α

def HorizonTest (P : Apparatus ρ w D) (N M : ℝ → ℕ)
    (hc : 0 < hubble c₀) (k : Spacelike V) (q : Menu c₀) (T : ℝ) : Prop :=
  ∀ K : Set Fock.Space, ∀ hK : IsCompact K, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      Issued P h (N h) (M h) hc k q K (shelf P hK h) ε ∧
      ∀ t : ℝ, T ≤ t → ∀ r : ℝ, 0 < r → ∀ m : ℕ,
        Options P h (N h) (M h) hc k q K (shelf P hK h) ε t r m

/-- The epoch threshold is fixed first. The Planck-scale threshold depends on the
    compact set and tolerance. The word budget is fixed before both. -/
theorem Capacity.horizon (hC : Capacity P N M) (hM : Tendsto M (𝓝[>] 0) atTop)
    (hc : 0 < hubble c₀) (k : Spacelike V) :
    ∃ q : Menu c₀, ∃ T : ℝ, HorizonTest P N M hc k q T := by
  obtain ⟨q,hq⟩ := coherent_upper hc k
  obtain ⟨T,hT⟩ := eventually_atTop.mp hq
  refine ⟨q,T,?_⟩
  intro K hK ε he
  filter_upwards [hC.issued hM hc k q hK he] with h hi
  refine ⟨hi,?_⟩
  intro t ht r hr m
  obtain ⟨h₁,h₂,h₃⟩ := hT t ht r hr m
  constructor
  · intro hm hs
    obtain ⟨l,v,α,hl,hv,hw,hg⟩ := h₁ hs
    exact ⟨l,v,α,hl,hv,hw,hi.test (hv.le.trans hm) (hw.le.trans hm) hl.left hl.right hg⟩
  · intro hm hs
    obtain ⟨l,v,α,hl,hg⟩ := h₂ hs
    exact ⟨l,v,α,hl,hi.test (hl.wl.trans hm) (hl.vl.trans hm) hl.left.left hl.right.left hg⟩
  intro hm hs
  obtain ⟨l,v,α,hl,hv,hw,hg⟩ := h₃ hs
  exact ⟨l,v,α,hl,hv,hw,hi.test (hl.wl.trans hm) (hl.vl.trans hm) hl.left.left hl.right.left hg⟩

#print axioms Capacity.horizon

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
