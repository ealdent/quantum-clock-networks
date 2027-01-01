import TorusCanonicalSurfaceFinite

/-! # Any nonzero ideal contrast gives a uniform finite physical contrast -/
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

variable {P : Apparatus ρ w D} {N : ℝ → ℕ} {b d : Trial}
variable {x y : Fock.Space} {r v : ℝ}

/-- Graph labels, smooth test data and a common reference specify the settings.
The pulse strengths are separate controls. -/
def Trial.ofGraph {T V : R} (ht : Spacelike T) (k : Spacelike V) (i : Index)
    (F : Data) : Trial := ⟨⟨T,ht,F⟩,V,k,i⟩

def Trial.prob (b : Trial) (x : Fock.Space) (r : ℝ) :=
  chance b.admissible x b.index b.test.T b.test.F r

theorem Trial.independent (b : Trial) (r : ℝ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    b.prob x r = b.prob y r := by
  rw [prob,prob,ADM.Slice.GraphFlux.chance_eq b.test.space b.admissible hx,
    ADM.Slice.GraphFlux.chance_eq b.test.space b.admissible hy]

theorem spread {p q P Q : ℝ} (h₁ : |P-p| < |p-q|/4)
    (h₂ : |Q-q| < |p-q|/4) : |p-q|/2 < |P-Q| := by
  have h := abs_add_le (p-P) (P-Q)
  have k := abs_add_le (p-P+(P-Q)) (Q-q)
  rw [show p-P+(P-Q)+(Q-q) = p-q by ring] at k
  rw [abs_sub_comm p P] at h
  linarith

/-- The two runs may differ in their launch, frame and physical time. Only
the aperture, apparatus and cutoff schedule are common. -/
theorem separate (hb : Calibrated P N b) (hd : Calibrated P N d)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : b.prob x r ≠ d.prob y v)
    (hK : IsCompact K) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β γ : ScaleTT.Frame, Pair.Matched s β → Pair.Matched s γ →
      ∀ t u : Reading a, ∀ z ∈ K, ‖z‖ = 1 → ∀ z' ∈ K, ‖z'‖ = 1 →
        |b.prob x r - d.prob y v| / 2 <
        |probability P b (N h) h β t z r true - probability P d (N h) h γ u z' v true| := by
  have he : 0 < |b.prob x r - d.prob y v| / 4 := by
    have hf := abs_pos.mpr (sub_ne_zero.mpr hne)
    positivity
  filter_upwards [hb.chance |r| hK he,hd.chance |v| hK he]
    with h hf hg β γ hm hn t u z hz h₁ z' hz' h₂
  refine spread ?_ ?_
  · conv_lhs => arg 1; arg 2; rw [b.independent r hx h₁]
    exact hf β hm t z hz r le_rfl
  · conv_lhs => arg 1; arg 2; rw [d.independent v hy h₂]
    exact hg γ hn u z' hz' v le_rfl

#print axioms Trial.independent
#print axioms separate
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
