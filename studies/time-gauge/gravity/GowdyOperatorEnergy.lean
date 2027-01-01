import GowdyOperatorLadder
import GowdyRenorm

/-!
# Exact action of a real quadratic form on a canonical packet
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Renorm
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1200000
namespace Packet

def quadraticAction (F : Form) (f : Packet) : Packet :=
  add (add (scale F.xx f.Q.Q) (scale F.sym (add f.P.Q f.Q.P))) (scale F.pp f.P.P)

def normalAction (F : Form) (f : Packet) : Packet :=
  add (add (scale F.mean (add f.lower.raise f))
    (scale (F.pair/2) f.raise.raise)) (scale (conj F.pair/2) f.lower.lower)

theorem normal_order (F : Form) (f : Packet) :
    (quadraticAction F f).read = (normalAction F f).read := by
  apply read_eq.mpr
  funext x
  simp only [quadraticAction,normalAction,P,raise,lower,D,ψ,Form.mean,Form.pair,
    Complex.mk_eq_add_mul_I,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

def energy (F : Form) (f : Packet) : H := (quadraticAction F f).read

theorem energy_action (F : Form) (f : Packet) :
    energy F f = (F.xx:ℂ) • f.Q.Q.read + (F.sym:ℂ) • (f.P.Q.read + f.Q.P.read) +
      (F.pp:ℂ) • f.P.P.read := by
  simp only [energy,quadraticAction,read_add,read_scale]

theorem energy_normal (F : Form) (f : Packet) :
    energy F f = (F.mean:ℂ) • (f.lower.raise.read + f.read)
      + (F.pair/2) • f.raise.raise.read + (conj F.pair/2) • f.lower.lower.read := by
  rw [energy,normal_order]
  simp only [normalAction,read_add,read_scale]

theorem energy_symmetric (F : Form) (f g : Packet) :
    ⟪f.read,energy F g⟫_ℂ = ⟪energy F f,g.read⟫_ℂ := by
  simp only [energy_action,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,P_symmetric,Q_symmetric]
  ring

def symbol (F : Form) (w z : ℂ) :=
  (F.mean:ℂ) * (conj w * z + 1) + F.pair/2 * (conj w)^2 + conj F.pair/2 * z^2

theorem energy_atom (F : Form) (q p r s : ℝ) :
    ⟪W q p vacuum,energy F (.atom r s)⟫_ℂ =
     symbol F (label q p) (label r s) * ⟪W q p vacuum,W r s vacuum⟫_ℂ := by
  rw [←read_atom,←read_atom r s,energy_normal]
  simp only [inner_add_right,inner_smul_right,adjoint,eigen₂,eigen,inner_smul_left,
    symbol]
  ring

theorem energy_ground (F : Form) :
    energy F ground = (F.mean:ℂ) • vacuum + F.pair • two := by
  have h : ground.lower.raise.read = 0 := by
    have h₀ : ground.lower.read = (scale 0 ground).read := by rw [ground_lower,read_scale,zero_smul]
    simp only [raise,read_add,read_scale,Q_congr h₀,D_congr h₀,Q_scale,D,zero_smul,
      smul_zero,add_zero]
  have h' : ground.lower.lower.read = 0 := by simp [ground,eigen₂,label]
  rw [energy_normal,h,h',ground_read,two]
  module

end Packet
#print axioms Packet.normal_order
#print axioms Packet.energy_action
#print axioms Packet.energy_normal
#print axioms Packet.energy_symmetric
#print axioms Packet.energy_atom
#print axioms Packet.energy_ground
end ADM.Gowdy.Operator
