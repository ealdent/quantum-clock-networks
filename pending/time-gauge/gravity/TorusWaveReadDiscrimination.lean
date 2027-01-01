import TorusWaveReadLeading

/-! # One binary test at the delay computed from the third derivative alone -/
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

theorem scaled_dark {D h ν : ℝ} (hc : ScanRange (A h) κ s ν d D h ε p q)
    (hn : ν ≠ 0) (hv : halfPeriod ν ≤ D) :
    survival A κ s p q h (halfPeriod ν / d^3) ≤ ε := by
  have ht := hc _ ⟨(duration_pos hn).le,hv⟩
  have hd := (norm_le_pi_norm
    (channels (fun _ => A h) κ s p q h (halfPeriod ν/d^3) - reference ν (halfPeriod ν))
    false).trans ht
  change ‖survival A κ s p q h (halfPeriod ν/d^3) - fringe ν (halfPeriod ν)‖ ≤ ε at hd
  rw [dark hn,sub_zero,Real.norm_eq_abs] at hd
  exact (le_abs_self _).trans hd

theorem leading_test (ha : Window u a) (ht : Triad i j k) (hn : leading u i j k ≠ 0)
    (he : 0 < ε) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ t : Test u a i j k d,
      ∀ (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (C : ℝ), price b ρ i j k d < C →
        ∃ p q, Probe b ρ i j k d C p q ∧
          ∀ (B : Family) (κ : ℝ), Alternative b ρ s i j k d B →
            ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ S : Section, Covers i j k S →
              let v := halfPeriod (cubic u i j k) / d^3
              survival (choosePath b ρ t.window (fun _ => S)) (-4/c) s p q h v ≤ ε ∧
              1-ε < survival B κ s p q h v := by
  have hm := cubic_ne hn
  filter_upwards [calibration ha ht hn (duration_pos hm).le he] with d hd
  obtain ⟨t,hr⟩ := hd
  refine ⟨t,fun b ρ C hc => ?_⟩
  obtain ⟨p,q,h,hj⟩ := hr b ρ C hc
  refine ⟨p,q,h,fun B κ hb => ?_⟩
  have hv := (div_pos (duration_pos hm) (pow_pos t.pos 3)).le
  have hg := (comparison h hb κ hv).eventually (lt_mem_nhds (show 1-ε < 1 by linarith))
  filter_upwards [hj,hg] with r h1 h2 S hS
  exact ⟨scaled_dark (A:=choosePath b ρ t.window (fun _ => S)) (h1 S hS).1 hm le_rfl,h2⟩

#print axioms scaled_dark
#print axioms leading_test

end ADM.Quantum.TorusAtlas.Clip.WaveRead
