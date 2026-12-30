import ModularTime.GowMoments

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}
def cost (s t : ℝ) :=
  1/(2*(min s t)^3)+3*|t-s|/(4*(min s t)^4)

theorem cost_pos (p : 0 < s) (r : 0 < t) : 0 < cost s t := by
  have := lt_min p r
  unfold cost
  positivity

theorem absorb {e a X : ℝ} (p : 0 ≤ e) (b : 0 ≤ a) (u : a ≤ 1)
    (d : 4+4*X^2 ≤ (e+2)^2) :
    a*X ≤ e/2+a^2 := by
  have k : (a*X)^2 ≤ (e/2+a^2)^2 := by
    have r := mul_nonneg (sq_nonneg e) (show 0 ≤ 1-a^2 by nlinarith)
    nlinarith only [r,mul_le_mul_of_nonneg_left d (sq_nonneg a),sq_nonneg (a^2)]
  exact le_of_sq_le_sq k (by positivity)

namespace Moments
variable (m : Moments h) {z X : ℝ}
abbrev slab (s t : ℝ) := Icc (min s t) (max s t)
theorem left_end (s t : ℝ) : s ∈ slab s t := ⟨min_le_left _ _,le_max_left _ _⟩
theorem right_end (s t : ℝ) : t ∈ slab s t := ⟨min_le_right _ _,le_max_right _ _⟩

theorem variation (p : 0 < s) (r : 0 < t) (w : z ∈ slab s t)
    (cap : ∀ u ∈ slab s t, |m.R u| ≤ X) :
    m.excess z ≤ m.excess s + (cost s t*h^3)*X := by
  have hh := m.hp
  have l := lt_min p r
  have c : 0 ≤ X := (abs_nonneg _).trans (cap s (left_end s t))
  have g (u : ℝ) (v : u ∈ slab s t) :
      ‖-slopeW h u*m.R u‖ ≤ 3*h^3/(4*(min s t)^4)*X := by
    rw [Real.norm_eq_abs,abs_mul,abs_neg]
    exact mul_le_mul (correction_bound hh l v.1).2 (cap u v) (abs_nonneg _) (by positivity)
  have i := (convex_Icc (min s t) (max s t)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u v => (m.fixed_deriv (l.trans_le v.1)).hasDerivWithinAt)
    g (left_end s t) w
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at i
  have d : |z-s| ≤ |t-s| := by
    rcases le_total s t with f|f
    · rw [slab,min_eq_left f,max_eq_right f] at w
      rw [abs_of_nonneg (sub_nonneg.mpr w.1),abs_of_nonneg (sub_nonneg.mpr f)]
      exact sub_le_sub_right w.2 _
    · rw [slab,min_eq_right f,max_eq_left f] at w
      rw [abs_of_nonpos (sub_nonpos.mpr w.2),abs_of_nonpos (sub_nonpos.mpr f)]
      linarith [w.1]
  have j := (le_abs_self _).trans (i.trans (mul_le_mul_of_nonneg_left d (by positivity)))
  have b (u : ℝ) (v : u ∈ slab s t) :
      |correction h u*m.R u| ≤ h^3/(4*(min s t)^3)*X := by
    rw [abs_mul]
    exact mul_le_mul (correction_bound hh l v.1).1 (cap u v) (abs_nonneg _) (by positivity)
  unfold fixed at j
  unfold excess cost
  have e : h^3/(4*(min s t)^3)*X+h^3/(4*(min s t)^3)*X+
      3*h^3/(4*(min s t)^4)*X*|t-s|=
      (1/(2*(min s t)^3)+3*|t-s|/(4*(min s t)^4))*h^3*X := by
    field_simp
    ring
  rw [← e]
  linarith only [j,(abs_le.mp (b z w)).2,(abs_le.mp (b s (left_end s t))).1]

end Moments
end ModularTime.Gowdy

