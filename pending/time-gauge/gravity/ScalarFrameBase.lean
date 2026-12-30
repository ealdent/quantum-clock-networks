import OrderGrade
import ExpandingHomogeneous

/-! # Dilation degrees and preservation of the finite scalar spectrum -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

def ShiftsScalar (d : ℤ) (A : Op) : Prop :=
  ∀ s p, rho s (A p) = character 1 d s • A (rho s p)

def PreservesScalar (A : Op) : Prop := ∀ ⦃p⦄, p ∈ scalarPoly → A p ∈ scalarPoly

variable {d j : ℤ} {A B : Op} {p : Wave}

theorem ShiftsScalar.on_eigen (ha : ShiftsScalar d A) (hp : Eigen rho 1 j p) :
    Eigen rho 1 (d+j) (A p) := by
  intro s
  rw [ha,hp s,map_smul,smul_smul,char_add]

theorem ShiftsScalar.homogeneous {a : L}
    (h : ∀ s z, v₀ (rescalar s z) a = Real.exp (d*s) * v₀ z a) :
    ShiftsScalar d (mult a) := by
  intro s p
  apply Subtype.ext
  funext z
  rw [rho_eval,mult_apply,h,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
    mult_apply,rho_eval,character,one_mul,Complex.ofReal_mul,mul_assoc]
  rfl

theorem ShiftsScalar.metric {a : L} (h : Geometry a) :
    ShiftsScalar 0 (mult a) := by
  apply ShiftsScalar.homogeneous
  intro s z
  rw [Int.cast_zero,zero_mul,Real.exp_zero,one_mul]
  exact h z _

theorem ShiftsScalar.scale (ha : ShiftsScalar d A) (c : ℂ) : ShiftsScalar d (c • A) := by
  intro s p
  rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,ha,smul_comm]

theorem PreservesScalar.from_eigen (h : ∀ j p, Eigen rho 1 j p → A p ∈ scalarPoly) :
    PreservesScalar A := by
  intro p hp
  refine scalar_flow.split (P := fun _ => True) ⊤ (fun _ _ => trivial) (p:=p) trivial hp
    (R' := fun p => A p ∈ scalarPoly) ?_ ?_ ?_
  · change A 0 ∈ scalarPoly
    rw [map_zero]
    exact scalarPoly.zero_mem
  · intro p q a b
    rw [map_add]
    exact scalarPoly.add_mem a b
  · exact fun j _ p _ e => h j p e

theorem ShiftsScalar.preserves (h : ShiftsScalar d A) : PreservesScalar A := by
  apply PreservesScalar.from_eigen
  intro j p hp
  change Spectrum 1 (fun _ => True) (fun s => forget (rho s (A p)))
  simp only [(h.on_eigen hp) _,map_smul]
  exact Spectrum.term _ (j := d+j) trivial

theorem PreservesScalar.bracket (ha : PreservesScalar A) (hb : PreservesScalar B) :
    PreservesScalar (br A B) := by
  intro p hp
  rw [br_apply]
  exact scalarPoly.sub_mem (ha (hb hp)) (hb (ha hp))

theorem PreservesScalar.tilt {a : L} (ha : PreservesScalar A)
    (hb : PreservesScalar (mult a)) (k : ℂ) : PreservesScalar (Response.tilt k a A) := by
  intro p hp
  rw [Response.tilt,LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.smul_apply]
  exact scalarPoly.add_mem
    (scalarPoly.add_mem (ha hp) (scalarPoly.smul_mem _ (ha.bracket hb hp)))
    (scalarPoly.smul_mem _ ((ha.bracket hb).bracket hb hp))

theorem square_degree : ShiftsScalar 2 (mult square) := by
  apply ShiftsScalar.homogeneous
  intro s z
  have e : region.read (rescalar s z) square = Real.exp (((2:ℤ):ℝ)*s) • region.read z square := by
    rw [square_at,square_at,rescalar_phi,show sigma (rescalar s z) = sigma z from fixed_sigma _ _,
      mul_smul_comm,pow_two,smul_mul_assoc,mul_smul_comm,smul_smul,← Real.exp_add,pow_two,
      show s+s = ((2:ℤ):ℝ)*s by push_cast; ring]
  exact (congrArg avg e).trans (map_smul avg _ _)

theorem PreservesScalar.frame (h : PreservesScalar A) (c a m : ℝ) :
    PreservesScalar (Response.frame c a m A) :=
  ((h.tilt (ShiftsScalar.metric volume_geom).preserves _).tilt
    (ShiftsScalar.metric ricci_geom).preserves _).tilt square_degree.preserves _

#print axioms PreservesScalar.from_eigen
#print axioms ShiftsScalar.preserves
#print axioms square_degree
#print axioms PreservesScalar.frame

end ADM.Quantum.Response.Order
