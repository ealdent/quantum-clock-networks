import TorusSharpDecode
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! # A single polynomial sequence for the saturated meter -/
noncomputable section
namespace ADM.Quantum.Sharp
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace
set_option maxHeartbeats 920000

variable {a k t y : ℝ}

/-- A real polynomial chosen for each truncation radius, independently of
the vector to which it will be applied. -/
def polynomials (ha : 0 < a) (hk : 0 < k) (n : ℕ) : Polynomial ℝ :=
  (exists_polynomial_near_of_continuousOn (-(a/2)) (a/2) (decode a k n)
    (decode_continuous ha hk (Nat.cast_nonneg n)).continuousOn
    (1/((n:ℝ)+1)) (by positivity)).choose

theorem polynomials_error (ha : 0 < a) (hk : 0 < k) (n : ℕ)
    (hy : y ∈ Icc (-(a/2)) (a/2)) :
    |(polynomials ha hk n).eval y - decode a k n y| < 1/((n:ℝ)+1) :=
  (exists_polynomial_near_of_continuousOn (-(a/2)) (a/2) (decode a k n)
    (decode_continuous ha hk (Nat.cast_nonneg n)).continuousOn
    (1/((n:ℝ)+1)) (by positivity)).choose_spec y hy

private theorem in_meter (ha : 0 < a) (hk : 0 < k) (t : ℝ) :
    smear (meter a k) t ∈ Icc (-(a/2)) (a/2) :=
  Ioo_subset_Icc_self ((meter_range ha hk) ▸ mem_range_self _)

/-- An explicit truncation term and a uniform polynomial error. -/
theorem polynomials_estimate (ha : 0 < a) (hk : 0 < k) (n : ℕ) (t : ℝ) :
    |(polynomials ha hk n).eval (smear (meter a k) t) - t| <
      1/((n:ℝ)+1) + max 0 (|t| - (n:ℝ)) := by
  refine lt_of_le_of_lt (abs_sub_le _
    (decode a k n (smear (meter a k) t)) _) ?_
  rw [decode_error ha hk (Nat.cast_nonneg n)]
  exact add_lt_add_right (polynomials_error ha hk n (in_meter ha hk t)) _

theorem polynomials_limit (ha : 0 < a) (hk : 0 < k) (t : ℝ) :
    Tendsto (fun n : ℕ => (polynomials ha hk n).eval (smear (meter a k) t))
      atTop (𝓝 t) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |t|)]
    with n hn
  have he := polynomials_error ha hk n (in_meter ha hk t)
  rw [decode_recover ha hk (show |t| ≤ (n:ℝ) from hn)] at he
  rw [Real.dist_eq]
  exact he.le

theorem polynomials_bound (ha : 0 < a) (hk : 0 < k) (n : ℕ) (t : ℝ) :
    |(polynomials ha hk n).eval (smear (meter a k) t)| ≤ |t|+1 := by
  let y := smear (meter a k) t
  have he := polynomials_error ha hk n (in_meter ha hk t)
  have he' : |(polynomials ha hk n).eval y - decode a k n y| ≤ 1 :=
    he.le.trans (div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  have hd : |decode a k n y| ≤ |t| := decode_dominated ha hk (Nat.cast_nonneg n) t
  rw [← sub_add_cancel ((polynomials ha hk n).eval y) (decode a k n y)]
  exact (abs_add_le _ _).trans ((add_le_add he' hd).trans_eq (add_comm _ _))

#print axioms polynomials_error
#print axioms polynomials_estimate
#print axioms polynomials_limit
#print axioms polynomials_bound

end ADM.Quantum.Sharp
