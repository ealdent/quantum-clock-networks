import TorusWaveReadClock

/-! # Einstein frequencies on all retained sections and all five exterior variants -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveRead
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open InsideWave Short AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open TorusRead (balanced balanced_unit probability probability_stable)
variable {α β : Labels} {p q : ℝ → ↥neutral} {R : Finset AllMode} {C : ℝ}
  {A : Family} {L K κ ν ε : ℝ}

def tone (u : Atlas s c) (i j k : Site) (d : ℝ) :=
  (-4/c)*splitEnergy u i j k d

theorem tone_ne (t : Test u a i j k d) : tone u i j k d ≠ 0 :=
  mul_ne_zero (div_ne_zero (by norm_num) u.branch) (sub_ne_zero.mpr (distinct_energies t))

def Correct (u : Atlas s c) (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (i j k : Site)
    (d : ℝ) (A : Family) := Stable A s ∧ ∀ w : Corner,
      Center A s (cornerLabel b ρ i j k d w) (cornerEnergy u i j k d w)

theorem calibrated (t : Test u a i j k d) (h : Probe b ρ i j k d C p q)
    (ha : Correct u b ρ i j k d A) : Dial A (-4/c) s (tone u i j k d) p q :=
  h.dial ha.1 (ha.2 low) (ha.2 high) (div_ne_zero (by norm_num) u.branch) (distinct_energies t)

theorem laws (t : Test u a i j k d) (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    {J : ℝ → Section} (hJ : ∀ᶠ h in 𝓝[>] (0:ℝ), Covers i j k (J h)) :
    let A := choosePath b ρ t.window J
    Correct u b ρ i j k d A ∧ ∀ g : Fin 5, Correct u b ρ i j k d (outside b ρ a g A) :=
  ⟨⟨stable b ρ t.window J,t.center b ρ J hJ⟩,fun g =>
    ⟨outside_stable b ρ _ _ (stable b ρ t.window J),shifted_center t b ρ hJ g⟩⟩

#print axioms tone_ne
#print axioms calibrated
#print axioms laws

end ADM.Quantum.TorusAtlas.Clip.WaveRead
