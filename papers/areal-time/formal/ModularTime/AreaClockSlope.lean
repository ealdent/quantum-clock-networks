import ModularTime.AreaSharpFit
import ModularTime.AreaDilation

/-! With an unknown shift the limiting inverse sensitivity is worst
at one end of the clock interval. The transformed target keeps the
first-order improvement away from this endpoint, also for large errors. -/
noncomputable section
namespace ModularTime.Gowdy.Sharp
open Dilation Real Set Finset
set_option maxHeartbeats 1400000
variable {l x y a m b h E c : ℝ}

def least (l a : ℝ) := ((2*a+3)*l^2)/8
def target (l a v : ℝ) := least l a*(v-l)+3*l/8*(v-l)^2

theorem target_diff (l a x y : ℝ) :
    target l a x - target l a y =
       (least l a+3*l/8*((x-l)+(y-l)))*(x-y) := by unfold target; ring

theorem stronger (hl : 0 < l) (hx : l ≤ x) (hy : l ≤ y)
    (ha : 0 ≤ a) (hm : a*l ≤ m) :
    |target l a x-target l a y| ≤ |cubic 1 x m-cubic 1 y m| := by
  have h0 := sub_nonneg.mpr hx
  have h1 := sub_nonneg.mpr hy
  have h2 := sub_nonneg.mpr hm
  let u := x-l
  let v := y-l
  let A := least l a+3*l/8*(u+v)
  let B := ((m-a*l)*(2*l+u+v)+a*l*(u+v)+u^2+u*v+v^2)/8
  have hn : 0 ≤ A := by unfold A least u v; positivity
  have hb : 0 ≤ B := by unfold B u v; positivity
  have he : cubic 1 x m-cubic 1 y m = (A+B)*(x-y) := by
    unfold A B u v least cubic
    ring
  rw [he,target_diff,abs_mul,abs_mul,abs_of_nonneg (add_nonneg hn hb)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact (abs_of_nonneg hn).trans_le (le_add_of_nonneg_right hb)

theorem gain (hl : 0 < l) (hx : l ≤ x) (hy : l ≤ y) (ha : 0 ≤ a) :
    (least l a+3*l/8*(x-l))*|x-y| ≤ |target l a x-target l a y| := by
  rw [target_diff,abs_mul]
  have h := sub_nonneg.mpr hy
  have h' := sub_nonneg.mpr hx
  rw [abs_of_nonneg (by unfold least; positivity : 0 ≤ least l a+3*l/8*((x-l)+(y-l)))]
  exact mul_le_mul_of_nonneg_right (add_le_add_left
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h) (by positivity)) _) (abs_nonneg _)

theorem fits (hh : 0 ≤ h) (hc : 0 < c) (ha : 0 < a) (he : 0 < E)
    (hb : b*a ≤ 2*E*c) :
    (E+b*h)/(a+c*h)^2 ≤ E/a^2 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ a*h by positivity),
    show 0 ≤ E*(c*h)^2 by positivity]

/-- A fixed finite resource shortfall is detected at distance x from
the endpoint if the chosen squared displacement is large enough
relative to x. -/
theorem margin {s r t d : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hcost : r^2 ≤ (1+t*d)*s^2) (hh : 4*t*d < h^2) :
    1 < (1+h^2/4)*s^2/r^2 := by
  rw [one_lt_div (by positivity)]
  linarith only [hcost,mul_lt_mul_of_pos_right hh (sq_pos_of_pos hs)]

end ModularTime.Gowdy.Sharp
