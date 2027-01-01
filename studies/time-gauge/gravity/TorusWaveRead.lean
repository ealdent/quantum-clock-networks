import TorusWaveReadPrice

/-! # A gravitational clock driven by an interior three-wave Einstein interaction -/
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

/-- Choose the closed triangle once. The small amplitude range does not depend
on the frame or on the desired slack in the particle bound. -/
theorem three_wave_clock (ha : Window u a) :
    ∃ i j k, Triad i j k ∧ cubic u i j k ≠ 0 ∧
      Tendsto (fun d => tone u i j k d/d^3) (𝓝[>] 0) (𝓝 (cubic u i j k)) ∧
      ∀ᶠ d in 𝓝[>] (0:ℝ), Test u a i j k d ∧ ¬ Pairwise (cornerEnergy u i j k d) ∧
        ∀ (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (C : ℝ), price b ρ i j k 1 < C →
          ∃ p q, Probe b ρ i j k d (d^2*C) p q ∧
            ∀ J : ℝ → Section, (∀ᶠ h in 𝓝[>] (0:ℝ), Covers i j k (J h)) →
              let A := choosePath b ρ ha J
              let ν := tone u i j k d
              Dial A (-4/c) s ν p q ∧
                ∀ g : Fin 5, Dial (outside b ρ a g A) (-4/c) s ν p q := by
  obtain ⟨i,j,k,ht,hn⟩ := triangle u
  refine ⟨i,j,k,ht,cubic_ne hn,coefficient ha ht hn,?_⟩
  filter_upwards [eventually_test ha ht hn] with d t
  refine ⟨t,no_pairwise t,fun b ρ C hc => ?_⟩
  have hx : price b ρ i j k d < d^2*C := by
    rw [quadratic_price t.ij b ρ k d]
    exact mul_lt_mul_of_pos_left hc (sq_pos_of_pos t.pos)
  obtain ⟨p,q,h⟩ := prepare t hx
  refine ⟨p,q,h,fun J hJ => ?_⟩
  obtain ⟨hl,hr⟩ := laws t b ρ hJ
  exact ⟨calibrated t h hl,fun g => calibrated t h (hr g)⟩

#print axioms three_wave_clock

end ADM.Quantum.TorusAtlas.Clip.WaveRead
