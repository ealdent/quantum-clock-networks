import TorusGravitonWedgeCancel

/-! # Uniform row bounds for every additive phase -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open LatticeCharge (Site idx)
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

namespace Wedge
open Real (cos)

variable {n : ℕ} {u : ℕ × ℕ} {l δ L : ℝ}

/-- Sum of the absolute errors in replacing one exact row by an arithmetic
progression of phases. -/
theorem row_shift (hu : u ∈ rows n) (hl : |l| ≤ L) (θ : ℝ) :
    |(∑ j ∈ Finset.range (n^2), cos (l*siteFreq (point n u j)+θ)) -
      (∑ j ∈ Finset.range (n^2), cos ((l*base n u+θ)+l*slope n u*j))| ≤ L * n := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (pos_of_row hu)
  rw [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b:=∑ _j ∈ Finset.range (n^2), L / (n:ℝ)) ?_ ?_
  · refine Finset.sum_le_sum (fun j hj => (cos_error _ _).trans ?_)
    rw [show l*siteFreq (point n u j)+θ-((l*base n u+θ)+l*slope n u*j) =
      l*(siteFreq (point n u j)-(base n u+slope n u*j)) by ring,abs_mul]
    exact (mul_le_mul hl (approximation hu (Finset.mem_range.mp hj)) (abs_nonneg _)
      ((abs_nonneg l).trans hl)).trans_eq (by ring)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow]
  exact le_of_eq (by field_simp)

theorem row_linear (hu : u ∈ rows n) (hd : 0 < δ) (hl : δ ≤ |l|) (hL : |l| ≤ L)
    (hn : 2*L/(n:ℝ) ≤ Real.pi) (θ : ℝ) :
    |∑ j ∈ Finset.range (n^2), cos (θ + l*slope n u*j)| ≤
      4*Real.pi/δ * n := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (pos_of_row hu)
  obtain ⟨h₁,h₂⟩ := slope_bounds hu
  have hs : 0 < slope n u := lt_of_lt_of_le (by positivity) h₁
  have he : δ/(4*n) ≤ |l*slope n u| := by
    rw [abs_mul,abs_of_pos hs]
    exact (show δ/(4*n) = δ*(1/(4*n)) by ring).trans_le
      (mul_le_mul hl h₁ (by positivity) (abs_nonneg _))
  have hg : |l*slope n u| ≤ Real.pi := by
    rw [abs_mul,abs_of_pos hs]
    exact (mul_le_mul hL h₂ hs.le ((abs_nonneg l).trans hL)).trans
      ((show L*(2/n) = 2*L/n by ring).trans_le hn)
  have hb := (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans (linear_sum θ hg (n^2))
  rw [mul_comm (δ/(4*n))] at hb
  exact ((le_div_iff₀ (by positivity : 0 < δ/(4*n))).mpr hb).trans_eq (by field_simp)

theorem row_bound (hu : u ∈ rows n) (hd : 0 < δ) (hl : δ ≤ |l|) (hL : |l| ≤ L)
    (hn : 2*L/(n:ℝ) ≤ Real.pi) (θ : ℝ) :
    |∑ j ∈ Finset.range (n^2), cos (l*siteFreq (point n u j)+θ)| ≤
      (L + 4*Real.pi/δ)*n := by
  have hs := row_shift hu hL θ
  have hb := row_linear hu hd hl hL hn (l*base n u+θ)
  rw [add_mul]
  have h := add_le_add hs hb
  apply le_trans _ h
  exact (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _))

#print axioms row_shift
#print axioms row_linear
#print axioms row_bound
end Wedge

end ADM.Quantum.Osgood.Pair
