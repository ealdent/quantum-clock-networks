import TorusParityDelay

/-! # A finite-shot decision using one even versus odd count after a single delay -/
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

open MeasureTheory
open TorusRead (Data repetitions sample_probability)
variable {A : Family} {p : ℝ → ↥neutral} {κ h D M η : ℝ} {N : ℕ}

def select (η : ℝ) (w : Data N) := 4 * η < |TorusRead.frequency w - 1/2|

theorem risk_yes {r : ℝ} (hr : r ∈ Icc 0 1) (he : 0 < η) (hn : 0 < N)
    (hy : 7*η ≤ |r-1/2|) :
    (TorusRead.sample r N).real {w | ¬ select η w} ≤ 1/(4 * (N:ℝ) * η^2) := by
  letI := sample_probability hr N
  refine (measureReal_mono ?_).trans ((repetitions hr N).error_bound hn he)
  intro w hw
  change η < |r-TorusRead.frequency w|
  have hg := not_lt.mp (show ¬ 4*η < |TorusRead.frequency w - 1/2| from hw)
  linarith only [hg,hy,he,abs_sub_le r (TorusRead.frequency w) (1/2)]

theorem risk_no {r : ℝ} (hr : r ∈ Icc 0 1) (he : 0 < η) (hn : 0 < N)
    (hy : |r-1/2| ≤ 2*η) :
    (TorusRead.sample r N).real {w | select η w} ≤ 1/(4 * (N:ℝ) * η^2) := by
  letI := sample_probability hr N
  refine (measureReal_mono ?_).trans ((repetitions hr N).error_bound hn he)
  intro w hw
  change 4*η < |TorusRead.frequency w - 1/2| at hw
  change η < |r-TorusRead.frequency w|
  rw [abs_sub_comm]
  linarith only [hw,hy,he,abs_sub_le (TorusRead.frequency w) r (1/2)]

theorem shots (hd : Distinct k A κ s p i j D M η h) (he : 0 < η) (hn : 0 < N) :
    (TorusRead.sample (reading k A κ s h (p h) D) N).real {w | ¬ select η w} ≤
      1/(4 * (N:ℝ) * η^2) ∧
    ∀ (B : Family) (l : ℝ), Limited i j k B l s h D M →
      (TorusRead.sample (reading k B l s h (p h) D) N).real {w | select η w} ≤
        1/(4 * (N:ℝ) * η^2) := by
  have hu := (launch_norm k (p h)).symm.trans hd.2.1
  exact ⟨risk_yes (initial_mem k A κ s h D hu) he hn hd.2.2.1,fun B l hb =>
    risk_no (initial_mem k B l s h D hu) he hn (hd.2.2.2 B l hb)⟩

#print axioms risk_yes
#print axioms risk_no
#print axioms shots

end ADM.Quantum.TorusAtlas.Clip.WaveParity
