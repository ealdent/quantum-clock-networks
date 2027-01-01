import ModularTime.AreaOrbit

/-! A recorded pointer coordinate as a proxy for the negative
dilation mean. Only the noise needs a second moment. -/
noncomputable section
namespace ModularTime.Gowdy.Cov
open Real Finset
set_option maxHeartbeats 1000000

def proxy (c x : ℝ) := (axis c).loss (axis x)
def slope (c x : ℝ) := 2 * (width c * (x/width x) - c)

theorem proxy_nonneg (c x : ℝ) : 0 ≤ proxy c x :=
  nonneg (axis_ground _) (axis_ground _).phys

theorem proxy_zero (c : ℝ) : proxy c c = 0 := by
  unfold proxy loss
  rw [self (axis_ground c),sub_self]

theorem width_min (x : ℝ) : 1 ≤ width x :=
  Real.one_le_sqrt.mpr (by linarith only [sq_nonneg x])

theorem tangent (c x y : ℝ) :
    proxy c x + slope c x * (y-x) ≤ proxy c y ∧
    proxy c y ≤ proxy c x + slope c x * (y-x) + width c * (y-x)^2 := by
  have h : 0 ≤ width x*width y - (1+x*y) := by
    have hn := proxy_nonneg x y
    rw [proxy,axis_gap] at hn
    linarith only [hn]
  have hx := width_pos x
  have hc := width_pos c
  have hl : 2*(width x*width y - (1+x*y)) ≤ width x * (y-x)^2 := by
    linarith only [sq_nonneg (width y-width x),width_sq x,width_sq y,
      mul_le_mul_of_nonneg_right (width_min x) (sq_nonneg (y-x))]
  unfold proxy slope
  rw [axis_gap,axis_gap]
  constructor
  · field_simp
    linarith only [mul_nonneg hc.le h,congrArg (fun z => width c*z) (width_sq x)]
  · field_simp
    linarith only [mul_le_mul_of_nonneg_left hl hc.le,
      congrArg (fun z => width c*z) (width_sq x)]

theorem posterior {V : Cov} (hv : V.phys) (c x : ℝ) :
    proxy c x ≤ (axis c).loss V + slope c x * (x+V.R) := by
  have h : proxy c (-V.R) ≤ (axis c).loss V := by
    have := normalize_le (axis_ground c) hv
    simpa [normalize,axis,proxy] using this
  linarith only [h,(tangent c x (-V.R)).1]

theorem variation (c x y : ℝ) :
    slope c y * (y-x) ≤ slope c x * (y-x) + 2 * width c * (y-x)^2 := by
  linarith only [(tangent c x y).2,(tangent c y x).2]

/-- A and B index classical outcomes and spectral values respectively.
The post-measurement state can be the average over many doublets.
The two conditional identities are compatible since the generator
commutes with the dilation. -/
theorem observed {A B : Type*} [Fintype A] [Fintype B] (c : ℝ)
    (w : A → B → ℝ) (x : B → ℝ) (y : A → ℝ) (V : A → Cov)
    (hw : ∀ i k, 0 ≤ w i k) (hv : ∀ i, (V i).phys)
    (hp : ∀ i, ∑ k, w i k * (x k+(V i).R) = 0)
    (hn : ∀ k, ∑ i, w i k * (y i-x k) = 0) :
    ∑ i, (∑ k, w i k) * proxy c (y i) ≤
      ∑ i, (∑ k, w i k) * (axis c).loss (V i) +
      2*width c * ∑ i, ∑ k, w i k * (y i-x k)^2 := by
  have h (i : A) (k : B) :
      w i k * proxy c (y i) ≤ w i k * (axis c).loss (V i) +
        2*width c * (w i k * (y i-x k)^2) + slope c (y i) * (w i k * (x k+(V i).R)) +
        slope c (x k) * (w i k * (y i-x k)) := by
    linarith only [mul_le_mul_of_nonneg_left (posterior (hv i) c (y i)) (hw i k),
      mul_le_mul_of_nonneg_left (variation c (x k) (y i)) (hw i k)]
  have h' (i : A) := sum_le_sum (s:=univ) (fun k _ => h i k)
  simp only [sum_add_distrib,← sum_mul,← mul_sum,hp,mul_zero,add_zero] at h'
  have hh := sum_le_sum (s:=univ) (fun i _ => h' i)
  have hz : ∑ i, ∑ k, slope c (x k)*(w i k*(y i-x k)) = 0 := by
    rw [sum_comm]
    simp only [← mul_sum,hn,mul_zero,sum_const_zero]
  rw [sum_add_distrib,hz,add_zero,sum_add_distrib,← mul_sum] at hh
  exact hh

end ModularTime.Gowdy.Cov
