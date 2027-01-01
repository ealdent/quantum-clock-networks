import RetardedProperPotential
import ConformalNormalTest

/-! # Removing the exact divergence at the chosen proper lapse

The spatial Stokes step is made only after both field variations.
It works at arbitrary nonzero scalar field.
-/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000


theorem free_split (s : R) : 2 * Half.subleading s = geom s + matter s := by
  have h := split (Interaction.const 0) 0 s
  simpa only [localTerm,Interaction.const,constR,mul_zero,map_zero,add_zero]
    using h

def rho (f k : R) : L := V k (chi f) - half L * (chi f * chi k)
def gravityCore (f k : R) : L :=
  rho f k * Conformal.curvature + 16 * B (chi f) (chi k)
def matterCore (f k : R) : L :=
  -(half L * rho f k) * B scalar scalar + 2 * B (V k (psi f)) scalar +
    2 * B (psi f) (psi k) - chi f * B (psi k) scalar - chi k * B (psi f) scalar

private theorem regroup {A : Type} [CommRing A] (x y d p h r w i j l : A) :
    ((x*y*d - h*(x*y)*p^2)*r + 8*l) + 8*w - 4*p*(x*j) - 4*p*(y*i) =
    (x*y*d - h*(x*p*(y*p)))*r + 16*w + 8*l - 4*(x*p*j + y*p*i + 2*w) := by
  ring

theorem VV_gravity_core (f k s : R) :
    V k (V f (geom s)) = Half.lapse s * (gravityCore f k +
      8 * lap (V k (chi f)) - 4 * lap (chi f * chi k)) := by
  rw [VV_geom,gravityCore,rho,lap_mul (chi f) (chi k),geoRest,V_chi,chi,chi,c_mul]
  exact congrArg (Half.lapse s * ·) (regroup (A := L) (c f) (c k) (V 1 weight) weight (half L)
    Conformal.curvature (B (c f * weight) (c k * weight)) (lap (c f * weight))
    (lap (c k * weight)) (lap (c f * c k * V 1 weight)))

theorem VV_matter_core (f k s : R) :
    V k (V f (matter s)) = Half.lapse s * matterCore f k := by
  rw [VV_matter,matterCore,rho,matterRest,V_chi,V_psi,chi,chi,psi,psi,c_mul]
  ring

theorem lap_vanish (z : Q) (a : L) : avg (region.read z (lap a)) = 0 := by
  simp only [lap,Electric.Chart.div,map_sum,Region.read_space,TorusSpace.stokes,
    Finset.sum_const_zero]

theorem lap_multiple (z : Q) (n : ℝ) (a : L) :
    avg (region.read z (constR L n * lap a)) = 0 := by
  rw [show constR L n * lap a = n • lap a from (Algebra.smul_def n (lap a)).symm,
    map_smul,map_smul,lap_vanish,smul_zero]

theorem gravity_stokes (z : Q) (f k : R) :
    region.calculus.value z (V k (V f (geom (sigma z)))) =
      avg (region.read z (gravityCore f k)) := by
  have e8 := lap_multiple z 8 (V k (chi f))
  have e4 := lap_multiple z 4 (chi f * chi k)
  rw [constR,map_ofNat] at e8 e4
  change avg (region.read z (V k (V f (geom (sigma z))))) = _
  rw [VV_gravity_core,map_mul (region.read z),lapse_unit,one_mul,read_sub,map_add (region.read z),
    map_sub avg,map_add avg,e8,e4,add_zero,sub_zero]

theorem geometric_core (z : Q) (f k : R) :
    2 * geometric z f k =
    avg (region.read z (gravityCore (sigma z*f) (sigma z*k) +
      matterCore (sigma z*f) (sigma z*k))) := by
  have h := congrArg (fun a : L => region.calculus.value z (V (sigma z*k) (V (sigma z*f) a)))
    (free_split (sigma z))
  simp only [two_mul,map_add,HJ.value_add,gravity_stokes,VV_matter_core] at h
  rw [two_mul,geometric,piece,h]
  change _ + avg (region.read z (Half.lapse (sigma z) * _)) = _
  rw [map_mul (region.read z),lapse_unit,one_mul,map_add (region.read z),map_add avg]

theorem chi_exact (f : R) : chi f = constR L (-1/8) * (psi f * scalar) := by
  rw [chi,weight,psi]
  ring

theorem rho_exact (f k : R) :
    rho f k = (constR L (-1/8) + constR L (-7/128) * scalar^2) * (psi f * psi k) := by
  rw [rho,chi_exact,chi_exact,V_mul,V_const,V_mul,V_displacement,V_scalar]
  apply region.extForm
  intro z
  apply eval_ext
  intro x
  simp only [coeff,read_sub,map_sub,map_mul,map_add,map_zero,map_ofNat,map_pow,constR,
    AlgHom.commutes]
  rw [show algebraMap ℝ ℝ (-1/8) = -1/8 from rfl,show algebraMap ℝ ℝ (3/16) = 3/16 from rfl,
      show algebraMap ℝ ℝ (-7/128) = -7/128 from rfl,
      show eval x (region.read z (half L)) = 1/2 from rfl]
  ring

#print axioms VV_gravity_core
#print axioms VV_matter_core
#print axioms gravity_stokes
#print axioms geometric_core
#print axioms rho_exact
end ADM.Quantum.Retarded
