import HalfRepresentation
import AlgebraicSpatial

/-! # Jets of a fixed-axis Lie derivative on the ADM label algebra -/
noncomputable section
namespace ADM.Quantum.Half.Dual
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 210000
set_option maxHeartbeats 950000

def jet (a : L) (z : Q) (u : R) := region.velocity z a ((tangent (Algebraic.axisX u)).X z)

def delta (t : R) (F : R → R) (u : R) := F (t*u) - t * F u

theorem jet_mul (a b : L) (z : Q) (u : R) :
    jet (a*b) z u = jet a z u * region.read z b + region.read z a * jet b z u :=
  region.velocity_mul _ _ _ _

theorem jet_test (f : R) (a : L) (z : Q) (u : R) :
    jet (region.constant f * a) z u = f * jet a z u := by
  rw [jet_mul,jet,Region.velocity_const,Region.read_const,zero_mul,zero_add]

#print axioms jet_mul
#print axioms jet_test
end ADM.Quantum.Half.Dual
