import Formal.ClockToleranceResolution

/-!
The signed difference of two rank-one maps. If the
first vector has unit norm and the mutual inner product
is real, the squared norm is at most the squared length
of the second vector after projection.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

open Selection
open scoped ComplexConjugate
variable {K : Type} [Fintype K] (e w u : K → ℂ)
def pairMap := dot w u • e - dot e u • w

theorem orth_bound (h : weight e = 1) (z : dot e w = 0) :
    weight (pairMap e w u) ≤ weight w * weight u := by
  have a : dot w e = 0 := by rw [← dual,z,map_zero]
  have b : dot w (removed e u) = dot w u := by
    rw [removed,dot_sub_r,dot_scale_r,a,mul_zero,sub_zero]
  have c := Readout.cauchy w (removed e u)
  rw [b,removed_mass e u h] at c
  have j : weight (dot w u • e) = Complex.normSq (dot w u) := by
    simp only [weight,Pi.smul_apply,smul_eq_mul,map_mul,← mul_sum]
    change Complex.normSq _ * weight e = _
    rw [h,mul_one]
  change weight (fun x => (dot w u • e) x - dot e u * w x) ≤ _
  rw [Readout.difference,j,dot_scale_r,a,mul_zero,mul_zero,Complex.zero_re]
  linarith only [c]

theorem pair_bound (h : weight e = 1) (z : conj (dot e w) = dot e w) :
    weight (pairMap e w u) ≤ weight w * weight u := by
  have p : pairMap e (removed e w) u = pairMap e w u := by
    rw [pairMap,removed,dot_sub_l,dot_scale_l,z,sub_smul,smul_sub,mul_smul,
      smul_comm (dot e w) (dot e u),pairMap]
    abel
  rw [← p]
  exact (orth_bound e _ u h (perpendicular e w h)).trans (mul_le_mul_of_nonneg_right
    ((removed_mass e w h).le.trans (sub_le_self _ (Complex.normSq_nonneg _))) (weight_nn _))

end ClockNetwork.Event
