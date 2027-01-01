import ADMLinearLapse
import ADMLocalBrackets

/-! # Spatial transport with a field-dependent lapse

The lapse transforms by its spatial derivative minus its response to a
change of metric and scalar. Both terms are needed when a separate
reference field is used to specify the slice.
-/
noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000

def Transport (X : Vec R) (a c : L) : Prop :=
  ∀ z, chart.dir X (region.read z a) =
    region.read z c + region.velocity z a ((tangent X).X z)

variable (u : Interaction) (Λ : ℝ) (N M : R) (z : Q)
variable {X : Vec R} {a c : L}

theorem value_add :
    region.calculus.value z (normal u Λ (N + M)).U =
    region.calculus.value z (normal u Λ N).U +
      region.calculus.value z (normal u Λ M).U := by
  simp only [value_potential, Metric.potential, Metric.H, integral, add_mul, map_add]

theorem Transport.kinetic (hc : Transport X a c) (F G : L) :
    (localNormal u Λ a).dA z ((tangent X).X z) (region.mom z F) (region.mom z G) -
      pairing (region.mom z F) ((tangent X).dX z ((localNormal u Λ a).A z (region.mom z G))) -
      pairing (region.mom z G) ((tangent X).dX z ((localNormal u Λ a).A z (region.mom z F))) =
      -pairing (region.mom z F) ((localNormal u Λ c).A z (region.mom z G)) := by
  have h := kinetic_transport u Λ (region.read z a) X z F G
  rw [hc z, kernel_add, map_add] at h
  rw [local_dA, local_A, local_A]
  linear_combination h


theorem Transport.potential (hc : Transport X a c) :
    pairing (region.mom z (localNormal u Λ a).U) ((tangent X).X z) =
      -region.calculus.value z (localNormal u Λ c).U := by
  have h := potential_transport u Λ (region.read z a) X z
  rw [hc z, value_add] at h
  rw [local_derivative, local_value]
  change pairing (region.mom z (potentialDensity u Λ (region.read z a))) ((tangent X).X z) +
    _ = _
  rw [h]
  abel

theorem local_DH (hc : Transport X a c) :
    D X * localH u Λ a - localH u Λ a * D X = Complex.I • localH u Λ c :=
  Calculus.DH region.locality (tangent X) (localNormal u Λ a) (localNormal u Λ c)
    (fun q => hc.kinetic u Λ q) (hc.potential u Λ)

theorem Transport.const (f : R) :
    Transport X (region.constant f) (region.constant (chart.dir X f)) := by
  intro q
  rw [Region.velocity_const, Region.read_const, Region.read_const, add_zero]

theorem Transport.mul {b d : L} (ha : Transport X a c) (hb : Transport X b d) :
    Transport X (a * b) (c*b+a*d) := by
  intro q
  rw [map_mul, Electric.Chart.dir_mul, ha q, hb q, Region.velocity_mul,
    map_add, map_mul, map_mul]
  ring

theorem Transport.real (r : ℝ) : Transport X (constR L r) 0 := by
  intro q
  rw [map_zero, Region.velocity_real, add_zero]
  change chart.dir X (algebraMap ℝ R r) = 0
  simp only [Electric.Chart.dir, Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero]

theorem Transport.add {b d : L} (ha : Transport X a c) (hb : Transport X b d) :
    Transport X (a + b) (c + d) := by
  intro q
  rw [map_add, Electric.Chart.dir_add, ha q, hb q, Region.velocity_add, map_add (region.read q)]
  abel

#print axioms Transport.kinetic
#print axioms Transport.potential
#print axioms local_DH
#print axioms Transport.mul
end ADM.Quantum
