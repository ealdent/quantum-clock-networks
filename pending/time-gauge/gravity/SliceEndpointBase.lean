import SliceContinuousMeter
import SliceConeCharacteristicBase

/-! # Coefficients for a positive band of characteristic roots -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Endpoint



def halfSq (a b : ℝ) : ℝ := ((a-b)/2)^2

def q (a b t : ℝ) : ℝ := (1-a*t)*(1-b*t)

def c : ℕ → ℝ
  | 0 => 1
  | n+1 => (2*(n:ℝ)+3)*c n/(2*(n:ℝ)+2)

def g (a b : ℝ) (n : ℕ) : ℝ := halfSq a b *
  ∑ k ∈ Finset.range (n+1), c k * c (n-k) * a^k * b^(n-k)

def w (a b : ℝ) (n : ℕ) : ℝ := halfSq a b *
  ∑ k ∈ Finset.range (n+1), a^k * b^(n-k)

def d (a b : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => -(a+b)/2
  | n+2 => -g a b n / (((n:ℝ)+1)*(n+2))

theorem c_zero : c 0 = 1 := rfl
theorem d_zero (a b : ℝ) : d a b 0 = 1 := rfl
#print axioms c_zero
#print axioms d_zero

end Endpoint

end ADM.Slice
