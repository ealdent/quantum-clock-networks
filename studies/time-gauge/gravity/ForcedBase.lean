import WeightTrace
import ADMVolumeSpatial

/-! # The first two powers of a diagonal inverse metric component -/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 200000

def diagInv (i : I) : L := metric.v * metric.b i i
def diagSq (i : I) : L := metric.v * (metric.b i i)^2

theorem read_diag (i : I) (z : Q) :
    region.read z (diagInv i) = (g z).v * (g z).b i i := by
  rw [diagInv,map_mul,read_v,read_b]

theorem read_sq (i : I) (z : Q) :
    region.read z (diagSq i) = (g z).v * ((g z).b i i)^2 := by
  rw [diagSq,map_mul,map_pow,read_v,read_b]

#print axioms read_diag
#print axioms read_sq
end ADM.Quantum.Forced
