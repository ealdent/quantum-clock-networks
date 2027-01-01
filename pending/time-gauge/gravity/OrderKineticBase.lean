import OrderGrade

/-! # Proper unit-lapse scalar kinetic operator on all polynomial waves -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

def scalarKernel : region.calculus.Normal :=
  region.normal (pureBlock (half L * metric.w)) 0

def scalarK : Op := Calculus.H region.locality scalarKernel

theorem scalarK_gamma (z : Q) (a b : L) :
    v₀ z (scalarKernel.N a b) =
      avg (region.mom z a none * (half R * (g z).w * region.mom z b none)) := by
  rw [(scalarKernel.sym z).on_atom]
  change pairing (region.mom z a) (block (region.read z (half L * metric.w)) (region.mom z b)) = _
  rw [block_pair,map_mul (region.read z),read_w,show region.read z (half L) = half R from
    (region.read z).commutes (1/2)]

theorem scalarK_half_gamma (z : Q) (a b : L) :
    v₀ z (scalarKernel.N a b) = v₀ z ((scalarNormal (sigma z)).N a b) := by
  rw [scalarK_gamma,scalar_gamma,coefficient_read,
    show region.read z Half.factor = nu z from rfl,mul_comm (sigma z),nu_sigma,one_mul]

theorem scalarK_at (p : Wave) (z : Q) :
    (scalarK p).val z = (kinetic (sigma z) p).val z := by
  obtain ⟨F,G,rfl⟩ := Domain.cases _ p
  rw [scalarK,kinetic,Calculus.H_wave,Calculus.H_wave]
  have e (q : Poly L) : Poly.ev (v₀ z) (Poly.kin scalarKernel.N q) =
      Poly.ev (v₀ z) (Poly.kin (scalarNormal (sigma z)).N q) := by
    rw [← Poly.evalKin_eq,← Poly.evalKin_eq]
    simp only [scalarK_half_gamma]
  have hu : scalarKernel.U = (scalarNormal (sigma z)).U := rfl
  simp only [Domain.wave,Domain.amp,Poly.H,Poly.ev_add,Poly.ev_mul,Poly.ev_lit,
    Poly.ev_atom,e,hu]

theorem rho_scalarK (s : ℝ) : rho s * scalarK = ex (-2*s) • scalarK * rho s := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext z
  change (rho s (scalarK p)).val z = (ex (-2*s) • scalarK (rho s p)).val z
  rw [rho_at,scalarK_at,fixed_sigma,← rho_at,
    show rho s (kinetic (sigma z) p) = ex (-2*s) • kinetic (sigma z) (rho s p)
      from LinearMap.congr_fun (rho_kinetic s (sigma z)) p,
    Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,Pi.smul_apply,
    Pi.smul_apply,scalarK_at]

#print axioms scalarK_gamma
#print axioms scalarK_at
#print axioms rho_scalarK

end ADM.Quantum.Response.Order
