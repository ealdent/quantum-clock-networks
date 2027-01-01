import SplitLimitBase

/-! # Commuting centered variables in one finite weighted sum -/
noncomputable section
namespace ADM.Split.IID
open Finset
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {ι E : Type} [Ring E] [Algebra ℂ E]

/-- Complex Gaussian moment polynomials in a scalar covariance. -/
def gaussian (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | k+2 => ((k:ℂ)+1) * z * gaussian z k

/-- Only one-site factorization against powers of the complementary sum
is required. The functional need not have a positivity structure. -/
structure Row (L : E →ₗ[ℂ] ℂ) (K : ι → E) (b : ι → ℂ) (V : ℂ) (B : ℕ → ℝ) : Prop where
  unit : L 1 = 1
  commute : ∀ x y, Commute (K x) (K y)
  centered : ∀ x, L (K x) = 0
  variance : ∀ x, L (K x ^ 2) = V
  bound : ∀ x p, ‖L (K x ^ p)‖ ≤ B p
  factor : ∀ x (T : Finset ι), x ∉ T → ∀ p q : ℕ,
    L (K x ^ p * (∑ y ∈ T, b y • K y) ^ q) =
      L (K x ^ p) * L ((∑ y ∈ T, b y • K y) ^ q)

#print axioms gaussian
#print axioms Row
end ADM.Split.IID
