import SplitShiftNoiseMode
import SplitShiftNoiseSmooth
import SplitShiftNoiseClock

/-! # The area clock rate bounds the shifted vacuum residual for both normal stencils -/
noncomputable section
namespace ADM.Split.ShiftNoise
open SplitLimit SplitWick TorusSpace Finset SplitADM Repeat
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

open Semi (displaced)
variable {n : ℕ}

open AxialData (general data)
open EvenNode (DB)
open Laplace (CE normalEdge)

/-- At fixed grid size, the shift and scalar can be tuned arbitrarily.
The transverse area rate still bounds the displaced residual for either normal. -/
theorem clock_rate (p : ℝ) (v a b : Cell n → ℝ) (t d : ℝ) (f : R) (r : ℝ) (X : Vec R) (c : ℂ) :
    let z := general p v a b t
    |d| * |t * p * mean n (sample n f)| ≤
      ‖Finite.embed (Semi.raw [C f] d z 1 + Semi.raw [DB r X] d z 1 - c • (1 : Repeat.State))‖ ∧
    |d| * |t * p * mean n (sample n f)| ≤
      ‖Finite.embed (Semi.raw [CE f] d z 1 + Semi.raw [DB r X] d z 1 - c • (1 : Repeat.State))‖ := by
  have hz := AxialData.flat_general p v a b t
  have he := AxialData.meanArea_rate p v a b t f X
  simp only [Semi.poisson_add_right (Semi.Smooth.grid _ _) (Semi.Smooth.grid _ _),
    Pi.add_apply, hz.meanArea_spatial, add_zero] at he
  have ho := clock_shift hz d (normal f) r X c
  have hn := clock_shift hz d (normalEdge f) r X c
  rw [he.1, neg_mul, neg_mul, abs_neg] at ho
  rw [he.2, neg_mul, neg_mul, abs_neg] at hn
  exact ⟨ho, hn⟩

theorem clock_unit (p : ℝ) (a b : Cell n → ℝ) (t d r : ℝ) (X : Vec R) (c : ℂ) :
    let z := data p a b t
    |d| * |t * p| ≤
      ‖Finite.embed (Semi.raw [C 1] d z 1 + Semi.raw [DB r X] d z 1 - c • (1 : Repeat.State))‖ ∧
    |d| * |t * p| ≤
      ‖Finite.embed (Semi.raw [CE 1] d z 1 + Semi.raw [DB r X] d z 1 - c • (1 : Repeat.State))‖ := by
  have h : mean n (sample n 1) = 1 := by
    simp only [mean_eq, sample, map_one, sum_const, card_univ, nsmul_eq_mul, mul_one,
      card_site, inv_mul_cancel₀ (count_pos n).ne']
  simpa only [h, mul_one, data] using
    clock_rate p (AxialData.transverse p a b) a b t d 1 r X c

#print axioms clock_rate
#print axioms clock_unit

end ADM.Split.ShiftNoise
