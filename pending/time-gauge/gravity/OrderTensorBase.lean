import HJScaleTest
import OrderAlgebra

/-! # Factoring the volume and first gradient term out of the gravitational phase -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace TensorSeries

/-- The parameter is exp(-2t/3), so correction c (j+1) enters power 2j+1. -/
def tail (c : ℝ) (n : ℕ) : Integrated :=
  if n % 2 = 0 then correction c (n / 2 + 1) else 0

theorem tail_even (c : ℝ) (j : ℕ) : tail c (2*j) = correction c (j+1) := by
  simp [tail]

theorem tail_odd (c : ℝ) (j : ℕ) : tail c (2*j+1) = 0 := by
  rw [tail,if_neg (by omega)]

def packet (c : ℝ) : ℕ → Wave := HJExp.wave M seed (tail c)

theorem packet_zero (c : ℝ) : packet c 0 = seed := HJExp.wave_zero _ _ _

theorem packet_step (c : ℝ) (n : ℕ) :
    ((n:ℂ)+1) • packet c (n+1) =
      ∑ i ∈ Finset.antidiagonal n, (Complex.I * ((i.1:ℂ)+1)) •
        M (tail c i.1) (packet c i.2) := by
  simpa only [packet,Finset.smul_sum,smul_smul] using HJExp.wave_step M seed (tail c) n

#print axioms tail_even
#print axioms tail_odd
#print axioms packet_zero
#print axioms packet_step

end TensorSeries
end Order

end ADM.Quantum.Response
