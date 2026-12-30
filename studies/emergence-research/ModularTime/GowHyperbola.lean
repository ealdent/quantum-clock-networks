import ModularTime.GowCollision

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}
namespace Collision

def highX (L w : ℝ) := L*(1+w^2)/(2*w)
def lowY (L w : ℝ) := L*(1-w^2)/(2*w)
def scale (w : ℝ) := 4*w^3/((1-w^4)*π)

theorem positive {w L : ℝ} (p : 0 < w) (u : w < 1) (l : 0 < L) :
    0 < highX L w ∧ 0 < lowY L w := by
  have m : 0 < 1-w^2 := sub_pos.mpr (pow_lt_one₀ p.le u (by decide))
  unfold highX lowY
  constructor <;> positivity

theorem delay {L w : ℝ} (l : 0 < L) (p : 0 < w) (u : w < 1) :
    (lowY L w)⁻¹-(highX L w)⁻¹=4*w^3/(L*(1-w^4)) := by
  have d : 0 < 1-w^4 := sub_pos.mpr (pow_lt_one₀ p.le u (by decide))
  have m : 0 < 1-w^2 := sub_pos.mpr (pow_lt_one₀ p.le u (by decide))
  unfold lowY highX
  field_simp
  ring

theorem same_second {w : ℝ} (L : ℝ) (p : 0 < w) :
    (highX L w)^2-(lowY L w)^2=L^2 := by
  unfold highX lowY
  field_simp
  ring

theorem fourth {w : ℝ} (L : ℝ) (p : 0 < w) :
    c₄ (highX L w) (lowY L w)=
      -L^4*(5*w^6+118*w^4+5*w^2+108)/(1024*w^2) := by
  unfold highX lowY c₄
  field_simp
  ring

theorem same_fourth {r w : ℝ} (L : ℝ) (p : 0 < w) (b : 0 < r)
    (e : 5*r^4*w^6+5*r^2*w^6+118*r^2*w^4=108) :
    c₄ (highX L w) (lowY L w)=c₄ (highX L (r*w)) (lowY L (r*w)) := by
  rw [fourth L p,fourth L (mul_pos b p)]
  have a : (5*w^6+118*w^4+5*w^2+108)*r^2=
      (5*(r*w)^6+118*(r*w)^4+5*(r*w)^2+108) := by
    linear_combination (1-r^2)*e
  rw [← a]
  field_simp

theorem construct : ∃ x y u v : ℝ,
    0 < x ∧ 0 < y ∧ 0 < u ∧ 0 < v ∧ y⁻¹-x⁻¹=π ∧ v⁻¹-u⁻¹=2*π ∧
    x^2-y^2=u^2-v^2 ∧ c₄ x y=c₄ u v := by
  obtain ⟨r,w,p,b,h,j,m,n⟩ := choose_ratio
  have a : 0 < r := by linarith
  have d : 0 < 1-w^4 := sub_pos.mpr (pow_lt_one₀ b.le h (by decide))
  have c : 0 < 1-(r*w)^4 :=
    sub_pos.mpr (pow_lt_one₀ (mul_pos a b).le j (by decide))
  have y : 0 < π := pi_pos
  have l : 0 < scale w := by unfold scale; positivity
  obtain ⟨g,k⟩ := positive b h l
  obtain ⟨i,f⟩ := positive (mul_pos a b) j l
  refine ⟨_,_,_,_,g,k,i,f,?_,?_,?_,same_fourth _ b a n⟩
  · rw [delay l b h,scale]
    field_simp
  · rw [delay l (mul_pos a b) j,scale]
    rw [mul_pow] at c
    field_simp
    apply mul_right_cancel₀ (pow_ne_zero 3 b.ne')
    linarith only [m]
  · rw [same_second _ b,same_second _ (mul_pos a b)]

end Collision
end ModularTime.Gowdy

