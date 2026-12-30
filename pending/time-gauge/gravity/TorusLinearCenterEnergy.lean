import TorusAtlasUnits
import TorusResponseExpansion
import LatticeChartLinearMixed

/-! # The quadratic energy of a finite section with all five shears -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.LinearCenter
open TorusSpace Wheeler LatticeLift LatticeReduced
open LatticeCharge (Site idx)
open LatticeAtlas (coefficient)
open LatticeChart (crossEnergy)
open TorusModuli (uniform uniform_probe)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000

variable {S : Finset Site}

/-- A constant shear contributes no spatial derivative, even in the presence of waves. -/
theorem curvature_waves (x : TorusModuli.Coord S) :
    EinsteinVertex.quadratic (TorusModuli.field x) =
      EinsteinVertex.quadratic (LatticeChart.field x.2) := by
  have hz : EinsteinVertex.gradient (uniform x.1) = 0 := by
    funext i j k
    exact (uniform_probe x.1).constant j k i
  rw [EinsteinVertex.quadratic, EinsteinVertex.quadratic, TorusModuli.field,
    EinsteinVertex.gradient_add, hz, zero_add]

theorem kinetic_scale (r : ℝ) : (Real.exp r ^ 3)⁻¹ = Real.exp (-3*r) := by
  rw [neg_mul, Real.exp_neg, ← Real.exp_nat_mul]
  norm_num

/-- The only extra quadratic term is the Euclidean shear momentum energy. -/
theorem quadratic_split (r : ℝ) (x p : TorusModuli.Coord S) :
    quadratic r (TorusModuli.field x) (TorusModuli.field p) =
      quadratic r (LatticeChart.field x.2) (LatticeChart.field p.2) +
        Real.exp (-3*r) * ∑ g, p.1 g * p.1 g := by
  rw [quadratic, mul_sub, dual_self, TorusModuli.field_pair, TorusModuli.coordPair,
    curvature_waves, LatticeChart.field, LatticeChart.field, quadratic_eq, potential_eq,
    kinetic_scale]
  ring

/-- The two wave quadratures at every site and the homogeneous kinetic block. -/
def cross (r : ℝ) (x p y z : TorusModuli.Coord S) : ℝ :=
  crossEnergy r x.2 p.2 y.2 z.2 + 2 * Real.exp (-3*r) * ∑ g, p.1 g * z.1 g

theorem energy_add (r : ℝ) (x p y z : TorusModuli.Coord S) :
    quadratic r (TorusModuli.field (x+y)) (TorusModuli.field (p+z)) =
      quadratic r (TorusModuli.field x) (TorusModuli.field p) +
      quadratic r (TorusModuli.field y) (TorusModuli.field z) + cross r x p y z := by
  have he : (∑ g, (p.1 g + z.1 g) * (p.1 g + z.1 g)) =
      (∑ g, p.1 g * p.1 g) + (∑ g, z.1 g * z.1 g) + 2 * ∑ g, p.1 g * z.1 g := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by ring
  simp only [quadratic_split, Prod.snd_add, Prod.fst_add, Pi.add_apply, he,
    LatticeChart.energy_polarize, cross]
  ring

theorem wave_momentum (r : ℝ) (q p : Coord) {i : Site} (hi : i ∈ S) (k : Fin 2) :
    cross r (projectCoord S q) (projectCoord S p) 0 (projectCoord S (wave i k)) =
      2 * Real.exp (-3*r) * coefficient p.2 (idx i k) := by
  rw [project_wave hi, cross]
  simp only [Prod.snd_zero, LatticeChart.cross_p, kinetic_scale, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  rfl

theorem wave_position (r : ℝ) (q p : Coord) {i : Site} (hi : i ∈ S) (k : Fin 2) :
    cross r (projectCoord S q) (projectCoord S p) (projectCoord S (wave i k)) 0 =
      Real.exp r / 2 * TensorForm.K (idx i k)^2 * coefficient q.2 (idx i k) := by
  rw [project_wave hi, cross]
  simp only [Prod.snd_zero, Prod.fst_zero, LatticeChart.cross_x, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero, TensorForm.K, LatticeTT.freq_sq]
  change Real.exp r * LatticeTT.freqSq i.1.val / 2 * coefficient q.2 (idx i k) =
    Real.exp r / 2 * LatticeTT.freqSq i.1.val * coefficient q.2 (idx i k)
  ring

theorem shear_momentum (r : ℝ) (q p : Coord) (S : Finset Site) (g : Fin 5) :
    cross r (projectCoord S q) (projectCoord S p) 0 (projectCoord S (shearUnit g)) =
      2 * Real.exp (-3*r) * p.1 g := by
  rw [project_shear, cross]
  simp [crossEnergy, Pi.single_apply]
  rfl

theorem shear_position (r : ℝ) (q p : Coord) (S : Finset Site) (g : Fin 5) :
    cross r (projectCoord S q) (projectCoord S p) (projectCoord S (shearUnit g)) 0 = 0 := by
  rw [project_shear, cross]
  simp [crossEnergy]

#print axioms quadratic_split
#print axioms energy_add
#print axioms wave_momentum
#print axioms wave_position
#print axioms shear_momentum
#print axioms shear_position
end ADM.Quantum.TorusAtlas.LinearCenter
