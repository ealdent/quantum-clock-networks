import TorusCanonicalSurfaceCandidate

/-! # A common schedule preserves a direct gap and a gap in the disturbed field -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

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
open ADM.Slice.GraphFlux.ProperNormal
variable {ι : Type} {V : R}

def Resolves (P : Apparatus ρ w D) (N : ℝ → ℕ) (k : Spacelike V) (b d : Candidate) : Prop :=
  ∀ L : ℕ, ∃ q : Setting, L ≤ q.width ∧ L ≤ q.first ∧ L ≤ q.second ∧
  b.p q ≠ d.p q ∧ ∃ (hb : b.usable q) (hd : d.usable q),
  ∀ K : Set Fock.Space, IsCompact K →
    ∃ j l : ℕ, 0 < j ∧ 0 < l ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      Nonempty (Built P h (N h) (b.test k q hb)) ∧ Nonempty (Built P h (N h) (d.test k q hd)) ∧
      ∃ Y : Finset ↥neutral, (∀ y ∈ Y, y ∈ particles ∧ ‖y‖ = 1) ∧
      ∀ z ∈ K, ‖z‖ = 1 → ∃ y₀ ∈ Y, ‖y₀-P.initial h z‖ ≤ h ∧
        ∀ (W : Built P h (N h) (b.test k q hb)) (Z : Built P h (N h) (d.test k q hd)),
        ∀ β γ : ScaleTT.Frame, Pair.Matched s β → Pair.Matched s γ →
        ∀ t u : Reading a,
        |b.p q - d.p q| / 2 < |W.play (1/16) β t y₀ - Z.play (1/16) γ u y₀| ∧
        |b.p q - d.p q| / 2 < |W.after j (1/16) β t y₀ - Z.after l (1/16) γ u y₀|

theorem resolves_pair {P : Apparatus ρ w D} {N : ℝ → ℕ} {B : ι → Candidate}
    {k : Spacelike V} (hc : ∀ z : Choice B, Calibrated P N (loadCandidate B k z))
    (i j : ι) (hne : B i ≠ B j) : Resolves P N k (B i) (B j) := by
  intro L
  obtain ⟨q,hw,h₁,h₂,hi,hj,hp⟩ := Candidate.finite hne L
  refine ⟨q,hw,h₁,h₂,hp,hi,hj,?_⟩
  intro K hK
  have he : ((B i).test k q hi).prob (Fock.embed Fock.ground) (1/16) ≠
      ((B j).test k q hj).prob (Fock.embed Fock.ground) (1/16) := by
    rwa [Candidate.read,Candidate.read]
  have hb : Calibrated P N ((B i).test k q hi) := hc ⟨(i,q),hi⟩
  have hd : Calibrated P N ((B j).test k q hj) := hc ⟨(j,q),hj⟩
  have hr := separate_unread hb hd Fock.ground_norm Fock.ground_norm he hK
  rwa [Candidate.read,Candidate.read] at hr
#print axioms resolves_pair

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
