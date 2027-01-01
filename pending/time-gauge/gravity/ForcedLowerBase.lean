import ForcedBase

/-! # Reciprocal-volume-weighted covariant metric entries -/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 700000

def lower (i : I) : L := metric.w * metric.q i i
def lowerSq (i : I) : L := metric.w^3 * (metric.q i i)^2

theorem read_lower (i : I) (z : Q) :
    region.read z (lower i) = (g z).w * (g z).q i i := by
  rw [lower,map_mul,read_w,read_q]

theorem read_lowerSq (i : I) (z : Q) :
    region.read z (lowerSq i) = (g z).w^3 * ((g z).q i i)^2 := by
  rw [lowerSq,map_mul,map_pow,map_pow,read_w,read_q]

#print axioms read_lower
#print axioms read_lowerSq
end ADM.Quantum.Forced
