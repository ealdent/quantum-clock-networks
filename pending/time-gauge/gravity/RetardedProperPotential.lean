import RetardedProperScale

/-! # Exact contribution of a general scalar interaction

With proper lapse, the two variations cancel the first derivative of
the scalar potential at every smooth configuration.
-/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Weight

def coeff : L := constR L (3/16)
def force (u : Interaction) : L := u.slope - coeff * scalar * u.val

/-- The input interaction may include the constant cosmological term. -/
def mass (u : Interaction) : L :=
  (Chern.nextInteraction u).slope - coeff * (1 + coeff * scalar^2) * u.val

theorem coeff_eq : 3 * half L * constR L (-1/8) = -coeff := by
  apply region.extForm
  intro z
  apply eval_ext
  intro x
  simp only [coeff,map_mul,map_ofNat,read_neg,map_neg,constR,AlgHom.commutes]
  change (3:ℝ) * (1/2) * (-1/8) = -(3/16)
  norm_num

theorem coeff_twice : -(3:L) * constR L (-1/8) = 2 * coeff := by
  apply region.extForm
  intro z
  apply eval_ext
  intro x
  simp only [coeff,map_mul,map_ofNat,read_neg,map_neg,constR,AlgHom.commutes]
  change -(3:ℝ) * (-1/8) = 2 * (3/16)
  norm_num

theorem V_coefficient (f : R) : V f coeff = 0 := V_const _ _

theorem V_smeared (f s : R) :
    V f (smearedHalf s) = -(coeff * scalar * psi f) * smearedHalf s := by
  change V f (c s * halfDensity) = -(coeff * scalar * psi f) * (c s * halfDensity)
  rw [V_mul,V_c,V_half,chi,weight,psi]
  calc
    _ = 3 * half L * constR L (-1/8) * (scalar * c f * metric.w * c s * halfDensity) := by ring
    _ = _ := by rw [coeff_eq]; ring

theorem V_displacement (f k : R) :
    V k (psi f) = 2 * coeff * scalar * psi k * psi f := by
  rw [psi,psi,V_mul,V_c,V_w,chi,weight]
  rw [← coeff_twice]
  ring

theorem V_generator (u : Interaction) (s f : R) :
    V f (Half.generator u s) = smearedHalf s * psi f * force u := by
  rw [Half.generator,V_mul,V_smeared,V_interaction,force]
  ring

theorem V_force (u : Interaction) (k : R) :
    V k (force u) = psi k * (mass u - coeff * scalar * force u) := by
  have e : V k u.slope = (Chern.nextInteraction u).slope * psi k :=
    V_interaction k (Chern.nextInteraction u)
  have sub (a b : L) : V k (a-b) = V k a - V k b := map_sub (V k) a b
  rw [force,sub,e,V_mul,V_mul,V_coefficient,V_scalar,V_interaction,mass]
  ring

theorem VV_generator (u : Interaction) (s f k : R) :
    V k (V f (Half.generator u s)) = smearedHalf s * psi f * psi k * mass u := by
  rw [V_generator,V_mul,V_mul,V_smeared,V_displacement,V_force]
  ring

theorem read_displacement (z : Q) (f : R) :
    region.read z (psi (sigma z*f)) = f * nu z := by
  rw [psi,map_mul,read_c,read_w,← nu_sq]
  calc
    _ = f * nu z * (nu z * sigma z) := by ring
    _ = f * nu z := by rw [nu_sigma,mul_one]

theorem read_smeared (z : Q) : region.read z (smearedHalf (sigma z)) = (g z).v := by
  rw [smearedHalf,map_mul,Region.read_const,← sigma_sq,pow_two]
  rfl

theorem coupling_exact (u : Interaction) (z : Q) (f k : R) :
    coupling u z f k = avg (f*k*region.read z (mass u)) := by
  change avg (region.read z (V _ (V _ (Half.generator u _)))) = _
  rw [VV_generator,map_mul (region.read z),map_mul (region.read z),map_mul (region.read z),
    read_smeared,read_displacement,read_displacement]
  have e : (g z).v * (f * nu z) * (k * nu z) = f*k := by
    calc
      _ = f*k * ((g z).v * nu z^2) := by ring
      _ = _ := by rw [nu_sq,(g z).volume,mul_one]
  rw [e]

#print axioms V_generator
#print axioms V_force
#print axioms VV_generator
#print axioms coupling_exact
end ADM.Quantum.Retarded
