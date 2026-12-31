import SliceWeylBounded

/-! # Scalar coefficients and growth for the radiative exponential -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Pulse
open Filter Set
open Bounded
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000
variable {n N : ℕ} {a b : Mode → ℂ} {x : Core}

def coefficient (z : ℂ) (k : ℕ) : ℂ := z^k / (k.factorial : ℂ)

theorem coefficient_norm (z : ℂ) (k : ℕ) :
    ‖coefficient z k‖ = ‖z‖^k / (k.factorial : ℝ) := by
  rw [coefficient,norm_div,norm_pow,Complex.norm_natCast]

def mass (a : Mode → ℂ) : ℝ := ∑' k, ‖a k‖^2

theorem mass_nonneg (a : Mode → ℂ) : 0 ≤ mass a :=
  tsum_nonneg fun _ => sq_nonneg _

def growth (A : ℝ) (n k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, Real.sqrt (A * (4*((n:ℝ)+(j:ℝ))+2))

theorem growth_nonneg (A : ℝ) (n k : ℕ) : 0 ≤ growth A n k :=
  Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)

@[simp] theorem growth_zero (A : ℝ) (n : ℕ) : growth A n 0 = 1 := by simp [growth]

theorem growth_succ (A : ℝ) (n k : ℕ) :
    growth A n (k+1) = Real.sqrt (A * (4*((n:ℝ)+k)+2)) * growth A n k := by
  rw [growth,Finset.prod_range_succ,mul_comm,growth]

#print axioms growth_succ
#print axioms coefficient_norm

end ADM.Slice.Tidal.Fock.Pulse
