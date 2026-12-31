import ModularTime.AreaRatio

/-! Keep the exact coefficient of the power gain uncertainty. The higher
order remainder can have a coarse constant, uniform on 0 ≤ x ≤ L. -/
noncomputable section
namespace ModularTime.Gowdy.Pair
open Real Set
set_option maxHeartbeats 950000
variable {x L η h l u v a b : ℝ}

def remOne (L : ℝ) := L/2+L^2/16
def remPair (L : ℝ) := 192*(1+L)^2+2*remOne L

theorem component (hx : x ∈ Icc (0:ℝ) L) (hη : η ∈ Icc (0:ℝ) (1/2))
    (hh : h ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc 0 h) (hv : v ∈ Icc 0 h)
    (ha : |a-1| ≤ η*v^2) :
    0 < a ∧ 1/2 ≤ freq u x*a ∧ |freq u x*a-1| ≤ (1+L)*h^2 ∧
      |8*(freq u x*a-1)-x*u^2| ≤ 8*η*v^2+remOne L*h^4 := by
  let r := freq u x
  have hp : 0 ≤ L := hx.1.trans hx.2
  have h₁ : 0 ≤ r-1 := sub_nonneg.mpr (one u hx.1)
  have h₂ : r-1 ≤ L*h^2/8 := by
    have he : r-1 ≤ x*u^2/8 := by
      simpa [freq] using (gap u (le_refl 0) hx.1).2
    exact he.trans (by have := hx.1;have := hx.2;have := hu.1;have := hu.2;gcongr)
  have h₃ : |a-1| ≤ h^2/2 := by
    refine ha.trans ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul (by linarith [hη.2]) (pow_le_pow_left₀ hv.1 hv.2 2)
      (sq_nonneg _) (by norm_num)
  have h₄ := pow_le_one₀ hh.1 hh.2 (n:=2)
  have h₅ : 1/2 ≤ a := by linarith [(abs_le.mp h₃).1]
  have h₆ : a ≤ 3/2 := by linarith [(abs_le.mp h₃).2]
  have ha0 : 0 < a := by linarith
  refine ⟨ha0,h₅.trans (by nlinarith only [mul_nonneg h₁ ha0.le]),?_,?_⟩
  · change |r*a-1| ≤ _
    rw [show r*a-1 = (r-1)*a+(a-1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg h₁ ha0.le)]
    linarith only [h₃,mul_le_mul_of_nonneg_right h₆ h₁,h₂,sq_nonneg h,
      mul_nonneg hp (sq_nonneg h)]
  · have he : 8*(r*a-1)-x*u^2 = 8*(a-1) + 8*(r-1)*(a-1) - 4*(r-1)^2 := by
      have hg : r^2 = 1+x*u^2/4 := sq u hx.1
      linarith only [hg]
    rw [he]
    refine (abs_sub _ _).trans ((add_le_add_right (abs_add_le _ _) _).trans ?_)
    simp only [abs_mul,abs_of_nonneg h₁,abs_of_nonneg (sq_nonneg (r-1)),abs_of_pos
      (by norm_num : (0:ℝ)<4),abs_of_pos (by norm_num : (0:ℝ)<8)]
    have hm := mul_le_mul h₂ h₃ (abs_nonneg _) (by positivity)
    unfold remOne
    linarith only [hm,ha,pow_le_pow_left₀ h₁ h₂ 2]

theorem expansion (hx : x ∈ Icc (0:ℝ) L) (hη : η ∈ Icc (0:ℝ) (1/2))
    (hh : h ∈ Icc (0:ℝ) 1) (hl : l ∈ Icc 0 h)
    (ha : |a-1| ≤ η*h^2) (hb : |b-1| ≤ η*l^2) :
    |48*(avg (freq h x) (freq l x) a b - 1/2) - x*(h^2-l^2)| ≤
      8*η*(h^2+l^2)+remPair L*h^4 := by
  obtain ⟨b0,B,B',B''⟩ := component hx hη hh ⟨hh.1,le_refl h⟩ hl hb
  obtain ⟨a0,A,A',A''⟩ := component hx hη hh hl ⟨hh.1,le_refl h⟩ ha
  have hp : 0 ≤ L := hx.1.trans hx.2
  have h₀ := avg_affine (pos _ hx.1) (pos _ hx.1) a0 b0 B A B' A'
  have hd := (abs_sub_le (freq h x*b) 1 (freq l x*a))
  rw [abs_sub_comm 1] at hd
  have hc := mul_le_mul_of_nonneg_left (hd.trans (add_le_add B' A'))
    (by positivity : (0:ℝ) ≤ 2*((1+L)*h^2))
  unfold remPair
  apply abs_le.mpr
  obtain ⟨a₁,a₂⟩ := abs_le.mp A''
  obtain ⟨b₁,b₂⟩ := abs_le.mp B''
  obtain ⟨u₁,u₂⟩ := abs_le.mp (h₀.trans hc)
  constructor <;> linarith only [a₁,a₂,b₁,b₂,u₁,u₂]

end ModularTime.Gowdy.Pair
