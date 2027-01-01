import TorusWaveReadCompetitor

/-! # Quadratic preparation cost versus cubic interference -/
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

open AntiWick.Infinite.Packet.Chart (canonical_eq)

theorem unit_multiple (hij : i ≠ j) (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (k : Site) (d : ℝ) (w : Corner) :
    cornerLabel b ρ i j k d w = d • cornerLabel b ρ i j k 1 w := by
  change InsideWave.label b ρ i j k d _ _ _ = d • InsideWave.label b ρ i j k 1 _ _ _
  funext m
  rw [Pi.smul_apply]
  rcases m with g|⟨l,e⟩
  · rw [label_shear,label_shear,smul_zero]
  cases e <;> apply Complex.ext <;>
    simp [InsideWave.label,canonical_eq,encode,qr,Clip.pi,position,momentum hij] <;>
    split_ifs <;> ring

theorem multiple_power (d : ℝ) (α : Labels) : power (d • α) = d^2 * power α := by
  simp only [power,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,tsum_mul_left]

theorem quadratic_price (hij : i ≠ j) (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (k : Site) (d : ℝ) : price b ρ i j k d = d^2 * price b ρ i j k 1 := by
  rw [price,price,unit_multiple hij b ρ k d low,unit_multiple hij b ρ k d high,
    multiple_power,multiple_power,mul_max_of_nonneg _ _ (sq_nonneg d)]

#print axioms unit_multiple
#print axioms quadratic_price

end ADM.Quantum.TorusAtlas.Clip.WaveRead
