import ADMLocalTransport
import WeightHalfSymbol
import HJTilt

/-! # Local lapse operators with a half-density smearing

The half-weight lapse coefficient is an element of the same local
configuration algebra as the metric. It multiplies the energy density
before integration, including in the kinetic kernel.
-/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 850000

def factor : L := metric.w * halfDensity
def lapse (N : R) : L := region.constant N * factor
def halfH (u : Interaction) (Λ : ℝ) (N : R) : Module.End ℂ Wave :=
  localH u Λ (lapse N)
def halfU (u : Interaction) (Λ : ℝ) (N : R) : L :=
  lapse N * energyDensity u Λ
def halfK (N : R) : Module.End ℂ Wave :=
  Calculus.H region.locality (region.normal (lapseKernel (lapse N)) 0)
def halfGamma (N : R) (a b : L) : L :=
  (localNormal (Interaction.const 0) 0 (lapse N)).N a b

theorem factor_eq : factor = halfDensityInv := by
  rw [factor,halfDensity,← mul_assoc,mul_comm metric.w,metric.volume,one_mul]

theorem factor_volume : factor * metric.v = halfDensity := by
  rw [factor_eq,mul_comm,halfDensity]

theorem factor_sq : factor^2 = metric.w := by
  rw [factor_eq]
  apply region.extForm
  intro z
  rw [map_pow,read_w]
  have e := congrArg (· * (g z).w) (inv_sq_volume z)
  simpa only [mul_assoc,(g z).volume,mul_one,one_mul] using e

theorem factor_half : factor * halfDensity = 1 := by
  rw [← factor_volume,← mul_assoc,← pow_two,factor_sq,mul_comm,metric.volume]

theorem half_sq : halfDensity^2 = metric.v := by
  rw [← factor_volume,mul_pow,factor_sq,pow_two,← mul_assoc,mul_comm metric.w,
    metric.volume,one_mul]

theorem read_factor (z : Q) (x : Point) :
    eval x (region.read z factor) = (Real.sqrt (eval x (g z).v))⁻¹ := by
  rw [factor_eq,read_halfDensityInv]

theorem factor_pos (z : Q) (x : Point) : 0 < eval x (region.read z factor) := by
  rw [read_factor]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (g_positive z x))

theorem read_lapse (z : Q) (N : R) :
    region.read z (lapse N) = N * region.read z factor := by
  rw [lapse,map_mul,Region.read_const]

theorem halfH_at (u : Interaction) (Λ : ℝ) (N : R) (z : Q) (ψ : Wave) :
    (halfH u Λ N ψ).val z = (H u Λ (N * region.read z factor) ψ).val z := by
  rw [halfH,localH_at,read_lapse]

#print axioms factor_eq
#print axioms factor_volume
#print axioms factor_sq
#print axioms factor_half
#print axioms half_sq
#print axioms factor_pos
#print axioms halfH_at
end ADM.Quantum.Half
