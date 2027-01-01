import GraphPrincipal
import HJCounterterm

/-! # Local multipliers with arbitrary spatial envelopes -/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation
open TorusSpace Wheeler ContactOrder
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 1050000

def weighted (a : L) (f : R) := region.constant f * a

theorem weighted_value (a : L) (f : R) (z : Q) :
    region.calculus.value z (weighted a f) = avg (f * region.read z a) := by
  change avg (region.read z _) = _
  rw [weighted,map_mul,Region.read_const]

theorem weighted_velocity (z : Q) (a : L) (f : R) (h : Fields J) :
    region.velocity z (weighted a f) h = f * region.velocity z a h := by
  rw [weighted, Region.velocity_mul, Region.velocity_const, Region.read_const, zero_mul,zero_add]

def normalSpeed (N : R) := algebraMap ℝ R (-1/4) * N

theorem volume_kernel (N : R) (z : Q) (f : R) :
    (kernel N).A z (region.mom z (weighted metric.v f)) = kick z (normalSpeed N * f) := by
  change (kernel N).A z (region.mom z (smearedVolume f)) = _
  rw [volume_mom, kernel_A, unpack_pack, volume_symbol, kick, normalSpeed,
    Algebra.smul_def (-1/4 : ℝ), mul_assoc]

theorem gamma_response (N f h : R) (b : L) (z : Q) :
    region.calculus.value z (γ N (weighted metric.v f) (weighted b h)) =
      avg (h * ContactOrder.response b z (normalSpeed N * f)) := by
  rw [gamma_symm, γ, ((normal (Interaction.const 0) 0 N).sym z).on_atom]
  change pairing (region.mom z (weighted b h))
    ((kernel N).A z (region.mom z (weighted metric.v f))) = _
  rw [volume_kernel, ← region.euler, weighted_velocity]
  rfl

theorem gamma_along (N f : R) (a b : L) :
    mult (γ N (weighted a f) b) =
      mult (weighted (region.along ((kernel N).act (region.momenta b)) a) f) := by
  apply mult_eq
  apply (ofLabel_eq _ _).mpr
  intro z
  change region.calculus.value z _ = region.calculus.value z _
  rw [γ, ((normal (Interaction.const 0) 0 N).sym z).on_atom, weighted_value,
    Region.read_along, (kernel N).read]
  change pairing (region.mom z (weighted a f)) ((kernel N).A z (region.mom z b)) = _
  rw [← region.euler, weighted_velocity]
  rfl

theorem shift_along (w : J → L) (a : L) (f : R) :
    mult ((region.shift w).S (weighted a f)) = mult (weighted (region.along w a) f) := by
  apply mult_eq
  apply (ofLabel_eq _ _).mpr
  intro z
  change region.calculus.value z _ = region.calculus.value z _
  rw [(region.shift w).value, weighted_value, Region.read_along]
  change pairing (region.mom z (weighted a f)) (region.atPoint z w) = _
  rw [← region.euler, weighted_velocity]

theorem weighted_family {F : ℕ → Wave} {p : Wave} (h : Family F p) (a : L) (b : R) :
    Family (fun k => mult (weighted a (b * mode k)) (F k)) 0 := by
  have e (k : ℕ) : weighted a (b * mode k) = region.constant (mode k) * weighted a b := by
    rw [weighted,weighted,map_mul]
    ring
  simpa only [Smearing.sine, e, Complex.ofReal_zero, zero_smul] using
    h.weight Smearing.sine (weighted a b)

#print axioms weighted_value
#print axioms volume_kernel
#print axioms gamma_response
#print axioms gamma_along
#print axioms shift_along
#print axioms weighted_family
end ADM.Quantum.HJ.Oscillation
