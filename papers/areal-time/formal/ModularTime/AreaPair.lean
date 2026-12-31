import ModularTime.GowMetric

/-! A single comparison of two radial powers, using raw amplitudes and mode labels. -/
noncomputable section
namespace ModularTime.Gowdy.Pair
open Real Finset Set
variable {x y h L : ℝ}

def power (k g u v : ℝ) := k * ((g*u)^2 + (g*v)^2)

/-- The common gain can change arbitrarily between trials. -/
theorem gain_cancel {g : ℝ} (hg : g ≠ 0) (k u v w z : ℝ) :
    power k g u v ≤ power (2*k) g w z ↔ power k 1 u v ≤ power (2*k) 1 w z := by
  have f : ∀ a b c, power a g b c = g^2 * power a 1 b c := by
    intros; unfold power; ring
  rw [f, f, mul_le_mul_iff_right₀ (sq_pos_of_ne_zero hg)]

theorem rotation (a b : ℝ) (hab : a^2+b^2=1) (k g u v : ℝ) :
    power k g (a*u-b*v) (b*u+a*v) = power k g u v := by
  unfold power
  linear_combination k*g^2*(u^2+v^2)*hab

/-- x is inverse squared area and h is inverse frequency. -/
def freq (h x : ℝ) := √(1+x*h^2/4)
def response (h x : ℝ) := freq h x / (freq h x + freq (h/2) x)

theorem physical (h t : ℝ) : freq h (t⁻¹^2) = rate h t := by
  unfold freq rate q
  rw [div_eq_mul_inv h, mul_pow, mul_comm (h^2)]

theorem one (h : ℝ) (hx : 0 ≤ x) : 1 ≤ freq h x := by
  apply Real.one_le_sqrt.mpr
  exact le_add_of_nonneg_right (by positivity)

theorem pos (h : ℝ) (hx : 0 ≤ x) : 0 < freq h x := zero_lt_one.trans_le (one h hx)

theorem sq (h : ℝ) (hx : 0 ≤ x) : freq h x ^ 2 = 1+x*h^2/4 :=
  Real.sq_sqrt (by positivity)

theorem cap (hx : 0 ≤ x) (hxL : x ≤ L) (hh : h ∈ Icc (0:ℝ) 1) :
    freq h x ≤ freq 1 L := by
  unfold freq
  have hL := hx.trans hxL
  have := hh.1
  have := hh.2
  gcongr

/-- Exact secant, with no high-frequency truncation. -/
theorem secant (h : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (response h x - response h y) *
      (16 * (freq h x + freq (h/2) x) * (freq h y + freq (h/2) y) *
        (freq h x * freq (h/2) y + freq h y * freq (h/2) x)) =
      3*h^2*(x-y) := by
  have p := pos h hx
  have q := pos (h/2) hx
  have r := pos h hy
  have s := pos (h/2) hy
  have a : 0 < freq h x + freq (h/2) x := by positivity
  have b : 0 < freq h y + freq (h/2) y := by positivity
  calc
    _ = 16*((freq h x)^2*(freq (h/2) y)^2 - (freq h y)^2*(freq (h/2) x)^2) := by
      unfold response
      field_simp
      ring
    _ = _ := by rw [sq h hx, sq h hy, sq _ hx, sq _ hy]; ring

def sensitivity (L : ℝ) := 3/(128*(freq 1 L)^4)
theorem sensitivity_pos (hL : 0 ≤ L) : 0 < sensitivity L := by
  have := pos 1 hL
  unfold sensitivity
  positivity

theorem lower (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ L) (hh : h ∈ Icc (0:ℝ) 1) :
    sensitivity L * h^2 * (y-x) ≤ response h y - response h x := by
  have h0 := hx.trans hxy
  have h1 := h0.trans hy
  have h2 : h/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hx1 := cap hx (hxy.trans hy) hh
  have hx2 := cap hx (hxy.trans hy) h2
  have hy1 := cap h0 hy hh
  have hy2 := cap h0 hy h2
  have a := pos h hx
  have b := pos (h/2) hx
  have c := pos h h0
  have d := pos (h/2) h0
  have e := pos 1 h1
  have f := secant h h0 hx
  have hnn : 0 ≤ response h y - response h x := by
    have := sub_nonneg.mpr hxy
    exact nonneg_of_mul_nonneg_left (le_of_le_of_eq (by positivity) f.symm) (by positivity)
  unfold sensitivity
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity),← f]
  apply mul_le_mul_of_nonneg_left _ hnn
  calc
    _ ≤ 16*(freq 1 L + freq 1 L)*(freq 1 L + freq 1 L)*
        (freq 1 L * freq 1 L + freq 1 L * freq 1 L) := by gcongr
    _ = _ := by ring

end ModularTime.Gowdy.Pair
