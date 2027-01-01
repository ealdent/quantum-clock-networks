import GowdyVolumeGramTime

/-! # Positivity of integrated currents

All finite systems of momenta share one positive matrix of integrated
current on every time interval. Its off-diagonal entries are determined
by the endpoint data through the exact increment identity.
-/
noncomputable section
namespace ADM.Gowdy.VolumeGram
open History Filter MeasureTheory Set VolumeProp VolumeGraph VolumeSharp
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {N : ℕ} [NeZero N] (A : Lattice N E) (v : fixed A)
variable {s h t u k l D : ℝ}


private theorem integral_sum {ι : Type*} (a b : ℝ) (F : Finset ι) (p : ι → ℝ)
    (w : ι → ℂ) (i : ι) :
    (∫ t in a..b, ∑ j ∈ F, conj (w i) * w j * J A v t (p i) (p j)) =
      ∑ j ∈ F, conj (w i) * w j * integrated A v a b (p i) (p j) := by
  rw [intervalIntegral.integral_finset_sum]
  · simp only [intervalIntegral.integral_const_mul,integrated]
  intro j _
  exact (continuous_const.mul (J_continuous A v (p i) (p j))).intervalIntegrable _ _

theorem integrated_gram {ι : Type*} (a b : ℝ) (F : Finset ι) (p : ι → ℝ) (w : ι → ℂ) :
    (∑ i ∈ F, ∑ j ∈ F, conj (w i) * w j * integrated A v a b (p i) (p j)) =
      ((∫ t in a..b, ‖∑ i ∈ F, w i • leg A v t (p i)‖^2 : ℝ) : ℂ) := by
  have he : (∫ t in a..b, ∑ i ∈ F, ∑ j ∈ F, conj (w i) * w j * J A v t (p i) (p j)) =
      ∑ i ∈ F, ∑ j ∈ F, conj (w i) * w j * integrated A v a b (p i) (p j) := by
    rw [intervalIntegral.integral_finset_sum]
    · exact Finset.sum_congr rfl (fun i _ => integral_sum A v a b F p w i)
    intro i _
    apply Continuous.intervalIntegrable
    exact continuous_finset_sum _ fun j _ =>
      continuous_const.mul (J_continuous A v (p i) (p j))
  rw [← he,← intervalIntegral.integral_ofReal]
  exact intervalIntegral.integral_congr fun t _ => J_gram A v t F p w

theorem integrated_positive {ι : Type*} {a b : ℝ} (hab : a ≤ b) (F : Finset ι)
    (p : ι → ℝ) (w : ι → ℂ) :
    0 ≤ (∑ i ∈ F, ∑ j ∈ F, conj (w i) * w j * integrated A v a b (p i) (p j)).re := by
  rw [integrated_gram,Complex.ofReal_re]
  exact intervalIntegral.integral_nonneg_of_forall hab fun _ => sq_nonneg _

theorem integrated_eq (a b : ℝ) (hk : k ≠ 0) (hl : l ≠ 0) (hne : k ≠ l) :
    integrated A v a b k l = (K A v b k l - K A v a k l) /
      (Complex.I * ((l-k : ℝ) : ℂ)) := by
  rw [increment A v a b hk hl,mul_div_cancel_left₀ _
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne.symm)))]


#print axioms integrated_gram
#print axioms integrated_positive
#print axioms integrated_eq
end ADM.Gowdy.VolumeGram
