import ResponseGeometry
import ResponseAlgebra

/-! # Commutators with scalar translations at a fixed metric -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

def vertical (a : L) : region.calculus.Shift := region.shift (vert a)

theorem vert_at (a : L) (z : Q) : (vertical a).X z = vert (region.read z a) := by
  funext j
  cases j
  · rfl
  · exact map_zero (region.read z)

theorem vert_pair (z : Q) (a : L) (v : R) :
    pairing (region.mom z a) (vert v) = avg (region.mom z a none * v) := by
  rw [pairing_unpack]
  change avg (pair (unpack (region.mom z a)).1 (0:Tensor R) + _ ) = _
  rw [pair_zero,zero_add]
  rfl

theorem scalar_comm (r : R) (a : L) (p q : Poly L) (z : Q) :
    (br (kinetic r) (mult a) (Domain.wave region.calculus.value p q)).val z =
      -2 * Domain.amp region.calculus.value
        (Poly.gamma (scalarNormal r).N (.atom a) p)
        (Poly.gamma (scalarNormal r).N (.atom a) q) z :=
  Positivity.comm_wave region.locality (scalarNormal r) a p q z

theorem Geometry.scalar_null {a : L} (ha : Geometry a) (r : R) :
    br (kinetic r) (mult a) = 0 := by
  apply LinearMap.ext
  intro p
  obtain ⟨b,c,rfl⟩ := Domain.cases _ p
  apply Subtype.ext
  funext z
  have hv : (scalarNormal r).A z (region.mom z a) = 0 := by
    change vert (region.read z (coefficient r) * region.mom z a none) = 0
    rw [ha.no_scalar,mul_zero]
    funext j
    cases j <;> rfl
  have e (q : Poly L) : Poly.ev (region.calculus.value z)
      (Poly.gamma (scalarNormal r).N (.atom a) q) = 0 := by
    have h := (scalarNormal r).sym z
    rw [h.gamma_value,h.symm]
    change region.calculus.pair _ ((scalarNormal r).A z (region.mom z a)) = 0
    rw [hv,map_zero]
  rw [scalar_comm]
  simp only [Domain.amp,e,Complex.ofReal_zero,mul_zero,add_zero]
  rfl

theorem scalar_direction (r : R) (a b : L)
    (h : ∀ z, region.read z b =
      2 * (region.read z (coefficient r) * region.mom z a none)) :
    Complex.I • br (kinetic r) (mult a) = Calculus.D (vertical b) := by
  apply LinearMap.ext
  intro p
  obtain ⟨c,d,rfl⟩ := Domain.cases _ p
  apply Subtype.ext
  funext z
  have hv : (vertical b).X z =
      (scalarNormal r).A z (region.mom z a) + (scalarNormal r).A z (region.mom z a) := by
    rw [vert_at,h,two_mul]
    funext j
    cases j
    · rfl
    · exact (zero_add (0:R)).symm
  have e (p : Poly L) : Poly.ev (region.calculus.value z) (Poly.delta (vertical b).S p) =
      2 * Poly.ev (region.calculus.value z) (Poly.gamma (scalarNormal r).N (.atom a) p) := by
    have k := (scalarNormal r).sym z
    rw [region.calculus.delta_value z _ _ ((vertical b).value z),hv,map_add,
      k.gamma_value,k.symm,two_mul]
    rfl
  rw [LinearMap.smul_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
    scalar_comm,Calculus.D_wave]
  change Complex.I * (-2 * Domain.amp _ _ _ z) = -Complex.I * Domain.amp _ _ _ z
  simp only [Domain.amp,e,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

#print axioms vert_at
#print axioms vert_pair
#print axioms scalar_comm
#print axioms Geometry.scalar_null
#print axioms scalar_direction

end ADM.Quantum.Response
