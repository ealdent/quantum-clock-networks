import ModularTime.GowPhase

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}

namespace Ray
variable (r : Ray h s t a b)

def U (z : ℝ) := A (h/z)*r.v z-C (h/z)*r.y z
def V (z : ℝ) := B (h/z)*r.v z-D (h/z)*r.y z
def defect (z : ℝ) := residue*(h/z)^8*r.y z/h

theorem dU {z : ℝ} (p : 0 < z) :
    HasDerivAt r.U (r.V z/h+r.defect z) z := by
  convert ((dA p r.hp).mul (r.dv z p)).sub ((dC p r.hp).mul (r.dy z p)) using 1
  unfold V defect
  ring

theorem dV {z : ℝ} (p : 0 < z) :
    HasDerivAt r.V (-r.U z/h) z := by
  convert ((dB p r.hp).mul (r.dv z p)).sub ((dD p r.hp).mul (r.dy z p)) using 1
  unfold U
  ring

def left (z : ℝ) := cos ((z-s)/h)*r.U z-sin ((z-s)/h)*r.V z
def right (z : ℝ) := sin ((z-s)/h)*r.U z+cos ((z-s)/h)*r.V z

theorem dleft {z : ℝ} (p : 0 < z) :
    HasDerivAt r.left (cos ((z-s)/h)*r.defect z) z := by
  have x := ((hasDerivAt_id' z).sub_const s).div_const h
  convert (x.cos.mul (r.dU p)).sub (x.sin.mul (r.dV p)) using 1
  ring

theorem dright {z : ℝ} (p : 0 < z) :
    HasDerivAt r.right (sin ((z-s)/h)*r.defect z) z := by
  have x := ((hasDerivAt_id' z).sub_const s).div_const h
  convert (x.sin.mul (r.dU p)).add (x.cos.mul (r.dV p)) using 1
  ring

end Ray
end ModularTime.Gowdy

