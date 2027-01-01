import ScalarIdealSpatial
import ScalarFramePieces
import ShapeTowerSymbol

/-! # Splitting the kinetic operator at any prescribed lapse

The half-density conversion is made at one configuration for a single
action only. The resulting operators on the proper-lapse domain are
defined from local kernels before taking any commutators. -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000


def matterKernel (N : R) : region.calculus.Normal :=
  region.normal (pureBlock (region.constant N * half L * metric.w)) 0

def properMatter (N : R) : Op := Calculus.H region.locality (matterKernel N)

def properMetric (N : R) : Op := gravK N - properMatter N

theorem properMatter_one : properMatter 1 = scalarK := by
  rw [properMatter,matterKernel,map_one,one_mul]
  rfl

variable (N : R)

theorem matterKernel_gamma (z : Q) (a b : L) :
    region.calculus.value z ((matterKernel N).N a b) =
      avg (region.mom z a none * (N * half R * (g z).w * region.mom z b none)) := by
  rw [((matterKernel N).sym z).on_atom]
  change pairing (region.mom z a) (block (region.read z
    (region.constant N * half L * metric.w)) (region.mom z b)) = _
  rw [block_pair,map_mul (region.read z),map_mul (region.read z),read_w,
    Region.read_const,show region.read z (half L) = half R from (region.read z).commutes (1/2)]

theorem matterKernel_half (z : Q) (a b : L) :
    region.calculus.value z ((matterKernel N).N a b) =
      region.calculus.value z ((scalarNormal (N * sigma z)).N a b) := by
  rw [matterKernel_gamma,scalar_gamma,coefficient_read,
    show region.read z Half.factor = nu z from rfl,mul_assoc N (sigma z),
    mul_comm (sigma z),nu_sigma,mul_one]

theorem properMatter_at (p : Wave) (z : Q) :
    (properMatter N p).val z = (kinetic (N * sigma z) p).val z := by
  obtain ⟨F,G,rfl⟩ := Domain.cases _ p
  rw [properMatter,kinetic,Calculus.H_wave,Calculus.H_wave]
  have e (q : Poly L) :
      Poly.ev (region.calculus.value z) (Poly.kin (matterKernel N).N q) =
      Poly.ev (region.calculus.value z) (Poly.kin (scalarNormal (N * sigma z)).N q) := by
    rw [← Poly.evalKin_eq,← Poly.evalKin_eq]
    simp only [matterKernel_half]
  have hu : (matterKernel N).U = (scalarNormal (N * sigma z)).U := rfl
  simp only [Domain.wave,Domain.amp,Poly.H,Poly.ev_add,Poly.ev_mul,Poly.ev_lit,
    Poly.ev_atom,e,hu]

theorem properMetric_at (p : Wave) (z : Q) :
    (properMetric N p).val z = (gravity (N * sigma z) p).val z := by
  rw [properMetric,gravity,LinearMap.sub_apply,LinearMap.sub_apply,Submodule.coe_sub,
    Submodule.coe_sub,Pi.sub_apply,Pi.sub_apply,properMatter_at,Half.halfK_at,
    show region.read z Half.factor = nu z from rfl,mul_assoc N (sigma z),
    mul_comm (sigma z),nu_sigma,mul_one]

theorem properMatter_shifts : ShiftsScalar (-2) (properMatter N) := by
  intro s p
  apply Subtype.ext
  funext z
  rw [rho_eval,properMatter_at,show sigma (rescalar s z) = sigma z from fixed_sigma _ _,
    ← rho_eval,shifts_kinetic _ s,w_smul,w_smul,properMatter_at]

theorem properMetric_shifts : ShiftsScalar 0 (properMetric N) := by
  intro s p
  apply Subtype.ext
  funext z
  rw [rho_eval,properMetric_at,show sigma (rescalar s z) = sigma z from fixed_sigma _ _,
    ← rho_eval,shifts_gravity _ s,w_smul,w_smul,properMetric_at]

theorem properMatter_seed : properMatter N seed = 0 := by
  apply Subtype.ext
  funext z
  rw [properMatter_at,kinetic_seed]

theorem properMatter_atom (a : L) : properMatter N (atom a) = 0 := by
  apply Subtype.ext
  funext z
  rw [properMatter_at,kinetic_atom]

theorem properMatter_double (a b : L) :
    br (br (properMatter N) (mult a)) (mult b) =
      (-2:ℂ) • mult ((matterKernel N).N a b) := by
  have e := tower_double (pureBlock (region.constant N * half L * metric.w)) 0 a b
  rw [← tower_shift_along] at e
  exact e

theorem properMetric_double (a b : L) :
    br (br (properMetric N) (mult a)) (mult b) =
      (-2:ℂ) • mult ((normal (Interaction.const 0) 0 N).N a b - (matterKernel N).N a b) := by
  have h (x y : L) : mult (x-y) = mult x - mult y := map_sub multLinear x y
  rw [properMetric,left_sub,left_sub,gravK_double,properMatter_double,h]
  exact (smul_sub (-2:ℂ) (mult ((normal (Interaction.const 0) 0 N).N a b))
    (mult ((matterKernel N).N a b))).symm

theorem properMatter_null {a b : L} (h : Geometry a ∨ Geometry b) :
    mult ((matterKernel N).N a b) = 0 := by
  rw [← mult_zero]
  apply mult_by_value
  intro z
  rw [matterKernel_gamma,HJ.value_zero]
  rcases h with h|h
  · rw [h.no_scalar,zero_mul,map_zero]
  · rw [h.no_scalar,mul_zero,mul_zero,map_zero]

#print axioms properMatter_at
#print axioms properMetric_at
#print axioms properMatter_shifts
#print axioms properMetric_shifts
#print axioms properMatter_double
#print axioms properMetric_double
#print axioms properMatter_null
end ADM.Quantum.Response.Order
