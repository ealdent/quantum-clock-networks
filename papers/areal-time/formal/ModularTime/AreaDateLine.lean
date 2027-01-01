import ModularTime.AreaDateDenominator

/-! Each interior contact gives one affine upper bound for all trial speeds.
This version needs no inversion of the optimal speed parameter. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

variable {x y b : ℝ}

def dual (q x : ℝ) := (sin x)^2-q^2*scaleSq x
def scaleDeriv (x : ℝ) := 2*x*(cos x+x*sin x)/cos x^3

theorem scale_deriv (hx : x ∈ interiorBand) :
    HasDerivAt scaleSq (scaleDeriv x) x := by
  have hc := cosine_pos hx
  convert ((hasDerivAt_id' x).pow 2).div ((hasDerivAt_cos x).pow 2)
    (sq_pos_of_pos hc).ne' using 1
  unfold scaleDeriv
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem scale_positive (hx : x ∈ interiorBand) : 0 < scaleDeriv x := by
  have := left_pos hx
  have := sine_pos hx
  have := cosine_pos hx
  unfold scaleDeriv
  positivity

theorem contact_eq (hx : x ∈ interiorBand) :
    halfSlope x ^ 2*scaleDeriv x = 2*sin x*cos x := by
  have hs := sine_pos hx
  have hc := cosine_pos hx
  have hd := slope_positive hx
  have hp := left_pos hx
  rw [halfSlope,div_pow,sq_sqrt hd.le,scaleDeriv]
  field_simp
  unfold denominator
  field_simp
  ring

theorem dual_deriv (q : ℝ) (hx : x ∈ interiorBand) :
    HasDerivAt (dual q) ((halfSlope x^2-q^2)*scaleDeriv x) x := by
  convert ((hasDerivAt_sin x).pow 2).sub ((scale_deriv hx).const_mul (q^2)) using 1
  rw [sub_mul,contact_eq hx]
  ring

theorem band_between (hx : x ∈ interiorBand) (hy : y ∈ interiorBand) :
    Set.Icc x y ⊆ interiorBand :=
  fun _ ht => ⟨hx.1.trans_le ht.1,ht.2.trans_lt hy.2⟩

theorem tangent (hb : b ∈ interiorBand) (hx : x ∈ interiorBand) :
    dual (halfSlope b) x ≤ height b := by
  let q := halfSlope b
  have hd {z : ℝ} (hz : z ∈ interiorBand) := dual_deriv q hz
  rcases le_total x b with h|h
  · have hi := band_between hx hb
    have hm : MonotoneOn (dual q) (Set.Icc x b) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun t ht => (hd (hi ht)).continuousAt.continuousWithinAt)
        (fun t ht => (hd (hi (interior_subset ht))).hasDerivWithinAt)
      intro t ht
      have h0 : t ∈ Set.Icc x b := interior_subset ht
      have h1 := half_anti (hi h0) hb h0.2
      exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (half_positive hb).le h1 2))
        (scale_positive (hi h0)).le
    exact hm (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
  have hi := band_between hb hx
  have hm : AntitoneOn (dual q) (Set.Icc b x) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (hd (hi ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hd (hi (interior_subset ht))).hasDerivWithinAt)
    intro t ht
    have h0 : t ∈ Set.Icc b x := interior_subset ht
    have h1 := half_anti hb (hi h0) h0.1
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      (pow_le_pow_left₀ (half_positive (hi h0)).le h1 2)) (scale_positive (hi h0)).le
  exact hm (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h

theorem height_nonneg (hb : b ∈ interiorBand) : 0 ≤ height b := by
  have hp := left_pos hb
  have hs := sine_pos hb
  have hc := cosine_pos hb
  have hd := slope_positive hb
  rw [height,sub_nonneg,halfSlope,div_pow,sq_sqrt hd.le,scaleSq]
  field_simp
  rw [denominator]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (mul_cos_bound hb)
    (show 0 ≤ cos b by positivity),mul_nonneg hp.le (sq_nonneg (sin b))]

end ModularTime.Gowdy.HistoryReader.Date
