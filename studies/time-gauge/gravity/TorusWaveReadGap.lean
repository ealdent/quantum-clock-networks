import TorusWaveReadParity

/-! # Only two classes are required to isolate the third mixed difference -/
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

theorem einstein_symmetry (t : Test u a i j k d) :
    SymmetricCorners (cornerEnergy u i j k d) := by
  let b : ScaleTT.Frame := ⟨fun _ => 1,fun _ => zero_lt_one,1,zero_lt_one⟩
  let ρ : TorusQuantum.Width := ⟨1,zero_lt_one⟩
  have e : cornerEnergy u i j k d = fun w =>
      sample b ρ t.window none (cornerLabel b ρ i j k d w) :=
    funext fun w => ((t.at_corner b ρ w).sample_eq (J:=none) (by simp [Covers])).symm
  rw [e]
  exact labels_symmetric t.triad b ρ d (sample_inv b ρ t.window none)

def splitEnergy (u : Atlas s c) (i j k : Site) (d : ℝ) :=
  cornerEnergy u i j k d high - cornerEnergy u i j k d low

theorem splitting (t : Test u a i j k d) :
    4 * splitEnergy u i j k d = alternating (cornerEnergy u i j k d) :=
  (reduced (einstein_symmetry t)).symm

theorem distinct_energies (t : Test u a i j k d) :
    cornerEnergy u i j k d high ≠ cornerEnergy u i j k d low := by
  intro he
  apply t.nonzero
  rw [← contrast,← splitting t,splitEnergy,he,sub_self,mul_zero]

theorem pairwise_equal {f : Corner → ℝ} (h : SymmetricCorners f) (h₂ : Pairwise f) :
    f high = f low := by linarith [reduced h,pairwise_zero h₂]

theorem no_pairwise (t : Test u a i j k d) : ¬ Pairwise (cornerEnergy u i j k d) :=
  fun h => distinct_energies t (pairwise_equal (einstein_symmetry t) h)

#print axioms splitting
#print axioms distinct_energies
#print axioms pairwise_equal
#print axioms no_pairwise

end ADM.Quantum.TorusAtlas.Clip.WaveRead
