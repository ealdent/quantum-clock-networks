import TorusParitySignal

/-! # A neutral three-wave clock using one parity count and a test against bounded competing generators -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveParity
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

open InsideWave Short WaveRead AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open TorusRead (Ramp)
variable {p : ℝ → ↥neutral} {C : ℝ}

def Resolved (u : Atlas s c) (i j k : Site) (d : ℝ) (A : Family) (p : ℝ → ↥neutral) :=
  Curve k A (-4/c) s (WaveRead.tone u i j k d) p ∧
  (∃ r > 0, ∀ᶠ h in 𝓝[>] (0:ℝ),
    Ramp (reading k A (-4/c) s h (p h)) 0 r (WaveRead.tone u i j k d/2)) ∧
  (∀ r < |splitEnergy u i j k d|/2, ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ B ∈ Alternatives i j k, r < ‖(A h).H s - B‖) ∧
  ∀ M ≥ 0, ∃ D > 0, ∃ η > 0, ∀ᶠ h in 𝓝[>] (0:ℝ),
    Distinct k A (-4/c) s p i j D M η h

theorem resolve (t : Test u a i j k d) (hp : Input b ρ i j k d C p) {A : Family}
    (ha : Correct u b ρ i j k d A) : Resolved u i j k d A p :=
  ⟨signal t hp ha,parity_clock t hp ha,fun _ hr => distance t.triad hp ha hr,
    fun _ hm => contrast_at_delay t hp ha hm⟩

theorem one_counter (ha : Window u a) :
    ∃ i j k, Triad i j k ∧ cubic u i j k ≠ 0 ∧
      Tendsto (fun d => WaveRead.tone u i j k d/d^3) (𝓝[>] (0:ℝ)) (𝓝 (cubic u i j k)) ∧
      ∀ᶠ d in 𝓝[>] (0:ℝ), Test u a i j k d ∧ WaveRead.tone u i j k d ≠ 0 ∧
        ∀ (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (C : ℝ), price b ρ i j k 1 < C →
          ∃ p, Input b ρ i j k d (d^2*C) p ∧
            (∀ᶠ h in 𝓝[>] (0:ℝ), Clean (circular i j k) h (d^2*C) (launch k (p h))) ∧
            ∀ J : ℝ → Section, (∀ᶠ h in 𝓝[>] (0:ℝ), Covers i j k (J h)) →
              let A := choosePath b ρ ha J
              Resolved u i j k d A p ∧
              ∀ g : Fin 5, Resolved u i j k d (outside b ρ a g A) p := by
  obtain ⟨i,j,k,ht,hn⟩ := triangle u
  refine ⟨i,j,k,ht,cubic_ne hn,coefficient ha ht hn,?_⟩
  filter_upwards [eventually_test ha ht hn] with d t
  refine ⟨t,tone_ne t,fun b ρ C hc => ?_⟩
  have hx : price b ρ i j k d < d^2*C := by
    rw [quadratic_price t.ij b ρ k d]
    exact mul_lt_mul_of_pos_left hc (sq_pos_of_pos t.pos)
  obtain ⟨p,h⟩ := packet_at t low (max_lt_iff.mp hx).1
  refine ⟨p,h,h.finite.mono fun _ h' => launch_clean k h',fun J hJ => ?_⟩
  obtain ⟨hl,hr⟩ := laws t b ρ hJ
  exact ⟨resolve t h hl,fun g => resolve t h (hr g)⟩

#print axioms resolve
#print axioms one_counter

end ADM.Quantum.TorusAtlas.Clip.WaveParity
