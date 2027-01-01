import TorusWaveReadAngles

/-! # Gauge orbits of the interior triangle in oscillator labels -/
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

open AntiWick (turn)
open AntiWick.Infinite.Packet.Chart (canonical_eq)

theorem turn_label (t : Triad i j k) (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (d x y z : ℝ) {m : I} {v l r n : ℝ} (hi : Rotation m v i l) (hj : Rotation m v j r)
    (hk : Rotation m v k n) :
    turn (AntiWick.Infinite.component m) v (label b ρ i j k d x y z) =
      label b ρ i j k d (l*x) (r*y) (n*z) := by
  obtain ⟨hij,hik,hjk⟩ := t.distinct
  funext a
  rcases a with g | ⟨p,e⟩
  · simp only [turn,label_shear,mul_zero]
  simp only [turn]
  by_cases hp : p = i
  · subst p
    rw [hi e]
    cases e <;> apply Complex.ext <;>
      simp [InsideWave.label,canonical_eq,encode,qr,Clip.pi,position,momentum hij,hik] <;> ring
  by_cases hq : p = j
  · subst p
    rw [hj e]
    cases e <;> apply Complex.ext <;>
      simp [InsideWave.label,canonical_eq,encode,qr,Clip.pi,position,momentum hij,hij.symm,hjk] <;> ring
  by_cases hr : p = k
  · subst p
    rw [hk e]
    cases e <;> apply Complex.ext <;>
      simp [InsideWave.label,canonical_eq,encode,qr,Clip.pi,position,momentum hij,hik.symm,hjk.symm] <;> ring
  cases e <;> apply Complex.ext <;>
    simp [InsideWave.label,canonical_eq,encode,qr,Clip.pi,position,momentum hij,hp,hq,hr]

#print axioms turn_label

end ADM.Quantum.TorusAtlas.Clip.WaveRead
