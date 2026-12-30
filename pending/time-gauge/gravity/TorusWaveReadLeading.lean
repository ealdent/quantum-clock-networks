import TorusWaveReadScaled

/-! # A common cubic calibration on arbitrary compact delay intervals -/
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

def ScanRange (A : Path ↥neutral) (κ s ν d D h ε : ℝ) (p q : ℝ → ↥neutral) :=
  ∀ v ∈ Icc 0 D,
    ‖channels (fun _ => A) κ s p q h (v/d^3) - reference ν v‖ ≤ ε

theorem check_scale {D h : ℝ} (hd : 0 < d) {B : Path ↥neutral}
    (hv : ∀ v ∈ Icc 0 D, ‖reference (tone u i j k d) (v/d^3) -
      reference (cubic u i j k) v‖ ≤ ε/2)
    (hc : Check B κ s (tone u i j k d) (D/d^3) h (ε/2) p q) :
    ScanRange B κ s (cubic u i j k) d D h ε p q := by
  intro v ht
  have hp := pow_pos hd 3
  have hl := hc.2.2 (v/d^3) ⟨div_nonneg ht.1 hp.le,div_le_div_of_nonneg_right ht.2 hp.le⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (reference (tone u i j k d) (v/d^3)) _).trans
    ((add_le_add hl (hv _ ht)).trans_eq (add_halves ε))

def Scans (t : Test u a i j k d) (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (p q : ℝ → ↥neutral) (D h ε : ℝ) (S : Section) :=
  let P := choosePath b ρ t.window (fun _ => S) h
  let m := cubic u i j k
  ScanRange P (-4/c) s m d D h ε p q ∧
    ∀ g : Fin 5, ScanRange (Choice.shift (Short.frame b h) ρ a g P) (-4/c) s m d D h ε p q

theorem calibration (ha : Window u a) (ht : Triad i j k) (hn : leading u i j k ≠ 0)
    {D : ℝ} (hd : 0 ≤ D) (he : 0 < ε) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ t : Test u a i j k d,
      ∀ (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (C : ℝ), price b ρ i j k d < C →
        ∃ p q, Probe b ρ i j k d C p q ∧
          ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ S : Section, Covers i j k S → Scans t b ρ p q D h ε S := by
  filter_upwards [eventually_test ha ht hn,approx_reference ha ht hn D (half_pos he)] with d t hv
  refine ⟨t,?_⟩
  intro b ρ C hc
  obtain ⟨p,q,h⟩ := prepare t hc
  refine ⟨p,q,h,?_⟩
  filter_upwards [uniform t h (div_nonneg hd (pow_pos t.pos 3).le) (half_pos he)]
    with r hr S hS
  obtain ⟨hl,hu⟩ := hr S hS
  exact ⟨check_scale t.pos hv hl,fun g => check_scale t.pos hv (hu g)⟩

#print axioms check_scale
#print axioms calibration

end ADM.Quantum.TorusAtlas.Clip.WaveRead
