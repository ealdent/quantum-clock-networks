import TorusSharpPolynomial

/-! # A vector-independent comparison between any two decoder resolutions -/
noncomputable section
namespace ADM.Quantum.Sharp
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory AntiWick
open scoped Real
variable {f : ℝ → ℝ} {a C : ℝ}

open Polynomial
variable {k : ℝ}

private theorem cut_abs {n t : ℝ} (hn : 0 ≤ n) :
    |max (-n) (min n t)| = min n |t| := by
  rcases le_total 0 t with ht | ht
  · rw [max_eq_right (le_trans (neg_nonpos.mpr hn) (le_min hn ht)),
      abs_of_nonneg (le_min hn ht),abs_of_nonneg ht]
  · rw [min_eq_right (ht.trans hn), abs_of_nonpos (max_le (neg_nonpos.mpr hn) ht),
      abs_of_nonpos ht]
    rcases le_total (-n) t with h|h
    · rw [max_eq_right h,min_eq_right (by linarith)]
    · rw [max_eq_left h,min_eq_left (by linarith),neg_neg]

private theorem near_cut (ha : 0 < a) (hk : 0 < k) (n : ℕ) (t : ℝ) :
    abs (|(polynomials ha hk n).eval (smear (meter a k) t)| - min (n:ℝ) |t|) <
      1 / ((n:ℝ)+1) := by
  have hy : smear (meter a k) t ∈ Icc (-(a/2)) (a/2) :=
    Ioo_subset_Icc_self ((meter_range ha hk) ▸ mem_range_self _)
  rw [← cut_abs (Nat.cast_nonneg n),← decode_exact ha hk (Nat.cast_nonneg n)]
  exact lt_of_le_of_lt (abs_abs_sub_abs_le _ _) (polynomials_error ha hk n hy)

theorem polynomials_compare (ha : 0 < a) (hk : 0 < k) {n m : ℕ} (h : n ≤ m) (t : ℝ) :
    |(polynomials ha hk n).eval (smear (meter a k) t)| ≤
      |(polynomials ha hk m).eval (smear (meter a k) t)| + 1 := by
  have hn := (abs_lt.mp (near_cut ha hk n t)).2
  by_cases hz : n = 0
  · subst n
    rw [Nat.cast_zero,min_eq_left (abs_nonneg t),zero_add,div_one,sub_zero] at hn
    exact hn.le.trans (le_add_of_nonneg_left (abs_nonneg _))
  have hh (i : ℕ) (hi : 1 ≤ i) : 1 / ((i:ℝ)+1) ≤ 1/2 := by
    have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hi'])
  have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hz
  have hnm : (n:ℝ) ≤ m := by exact_mod_cast h
  have hmin := min_le_min_right |t| hnm
  linarith only [hn, (abs_lt.mp (near_cut ha hk m t)).1,
    hh n hn', hh m (hn'.trans h),hmin]

private theorem position_norm (v : Position) :
    ‖v‖^2 = ∫ t, ‖v t‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ),L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜:=ℂ) v v)]
  exact integral_congr_ae (Eventually.of_forall fun _ => inner_self_eq_norm_sq _)

def oneRead (ha : 0 < a) (hk : 0 < k) (n : ℕ) :=
  aeval (oneMeter ha k) (polynomials ha hk n)

theorem one_compare (ha : 0 < a) (hk : 0 < k) {n m : ℕ} (h : n ≤ m)
    (v : Fock Unit) :
    ‖oneRead ha hk n v‖^2 ≤ 2*(‖oneRead ha hk m v‖^2+‖v‖^2) := by
  let u (i : ℕ) := transform (oneRead ha hk i v)
  have he (i : ℕ) : ⇑(u i) =ᵐ[volume] fun t =>
      Complex.ofReal ((polynomials ha hk i).eval (smear (meter a k) t)) * transform v t :=
    transform_polynomial _ _ _ _
  have hu (i : ℕ) : ‖oneRead ha hk i v‖^2 = ∫ t, ‖u i t‖^2 := by
    rw [← position_norm,LinearIsometryEquiv.norm_map]
  have hv : ‖v‖^2 = ∫ t, ‖transform v t‖^2 := by
    rw [← position_norm,LinearIsometryEquiv.norm_map]
  have hm := (Lp.memLp (u m)).norm.integrable_sq
  have hw := (Lp.memLp (transform v)).norm.integrable_sq
  rw [hu,hu,hv,← integral_add hm hw,← integral_const_mul]
  refine integral_mono_ae (Lp.memLp (u n)).norm.integrable_sq
    ((hm.add hw).const_mul _) ?_
  filter_upwards [he n,he m] with t ht hs
  have hx : ‖u n t‖ ≤ ‖u m t‖ + ‖transform v t‖ := by
    rw [ht,hs,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (polynomials_compare ha hk h t)
      (norm_nonneg _)).trans_eq (by ring)
  change ‖u n t‖^2 ≤ 2*(‖u m t‖^2 + ‖transform v t‖^2)
  exact (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans
    (by nlinarith only [sq_nonneg (‖u m t‖ - ‖transform v t‖)])

#print axioms polynomials_compare
#print axioms one_compare

end ADM.Quantum.Sharp
