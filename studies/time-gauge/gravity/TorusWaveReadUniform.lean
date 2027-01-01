import TorusWaveReadAlternative

/-! # A single threshold for the full system, all larger sections and exterior alternatives -/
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

def Check (A : Path ↥neutral) (κ s ν D h ε : ℝ) (p q : ℝ → ↥neutral) :=
  let F : Family := fun _ => A
  Separates (survival F κ s p q h) (sine F κ s p q h) ν ∧
    survival F κ s p q h (halfPeriod ν) < ε ∧
    ∀ v ∈ Icc 0 D, ‖channels F κ s p q h v - reference ν v‖ ≤ ε

theorem Dial.check (hc : Dial A κ s ν p q) {D : ℝ} (hd : 0 ≤ D) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] 0, Check (A h) κ s ν D h ε p q :=
  hc.resolves.and ((hc.output.eventually (gt_mem_nhds he)).and (hc.law D hd ε he))

def FrameCheck (t : Test u a i j k d) (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (p q : ℝ → ↥neutral) (D h ε : ℝ) (S : Section) :=
  let A := choosePath b ρ t.window (fun _ => S) h
  let ν := tone u i j k d
  Check A (-4/c) s ν D h ε p q ∧
    ∀ g : Fin 5, Check (Choice.shift (Short.frame b h) ρ a g A) (-4/c) s ν D h ε p q

theorem uniform (t : Test u a i j k d) (h : Probe b ρ i j k d C p q)
    {D : ℝ} (hd : 0 ≤ D) (he : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ S : Section, Covers i j k S → FrameCheck t b ρ p q D r ε S := by
  classical
  apply Short.choose_all
  intro J
  let J' : ℝ → Section := fun r => if Covers i j k (J r) then J r else none
  have hs : ∀ᶠ r in 𝓝[>] (0:ℝ), Covers i j k (J' r) := by
    refine Eventually.of_forall fun r => ?_
    unfold J'
    split
    · assumption
    simp [Covers]
  obtain ⟨hl,hr⟩ := laws t b ρ hs
  have hm : ∀ᶠ r in 𝓝[>] 0, FrameCheck t b ρ p q D r ε (J' r) :=
    ((calibrated t h hl).check hd he).and
      (eventually_all.mpr fun g => (calibrated t h (hr g)).check hd he)
  filter_upwards [hm] with r hr hv
  rw [show J' r = J r from if_pos hv] at hr
  exact hr

#print axioms Dial.check
#print axioms uniform

end ADM.Quantum.TorusAtlas.Clip.WaveRead
