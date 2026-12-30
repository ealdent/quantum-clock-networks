import ModularTime.GowInvariant

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}

theorem direction {x y u v : ℝ} (a : 0 < x) (b : 0 < y) (c : 0 < u) (d : 0 < v)
    (eq : x^2-y^2=u^2-v^2) (ne : x≠y)
    (e : c₄ x y=c₄ u v) (f : c₆ x y=c₆ u v) :
    x=u ∧ y=v := by
  let m := x^2-y^2
  have n : m≠0 := sub_ne_zero.mpr (mt (sq_eq_sq₀ a.le b.le).mp ne)
  have r : y^2+m=x^2 := by unfold m;ring
  have w : v^2+m=u^2 := by unfold m;linarith
  have c1 : 0 < y^2+m := by rw [r];positivity
  have c2 : 0 < v^2+m := by rw [w];positivity
  have j : invariant m y=invariant m v := by
    unfold invariant level
    rw [r,w,Real.sqrt_sq a.le,Real.sqrt_sq c.le,combine_eq,combine_eq,eq,e,f]
  have t : y=v := le_antisymm
    (le_of_not_gt (fun h => separate d c2 n h j.symm))
    (le_of_not_gt (fun h => separate b c1 n h j))
  exact ⟨(sq_eq_sq₀ a.le c.le).mp (by rw [← r,← w,t]),t⟩

theorem two_phase {x u α β : ℝ} (a : 0 < x) (b : 0 < u)
    (eq : x^2*sin α^2=u^2*sin β^2)
    (tw : x^2*sin (2*α)^2=u^2*sin (2*β)^2) :
    x=u ∨ (sin α=0 ∧ sin β=0) := by
  rw [sin_two_mul,sin_two_mul] at tw
  by_cases e : sin α=0
  · have d : u^2*sin β^2=0 := by rw [← eq,e];ring
    exact Or.inr ⟨e,sq_eq_zero_iff.mp
      ((mul_eq_zero.mp d).resolve_left (by positivity))⟩
  have p : x^2*sin α^2≠0 := mul_ne_zero (by positivity) (pow_ne_zero _ e)
  have f : cos α^2=cos β^2 := by
    apply mul_left_cancel₀ p
    linear_combination tw/4 - cos β^2 * eq
  have s : sin α^2=sin β^2 := by
    linarith [cos_sq_add_sin_sq α,cos_sq_add_sin_sq β]
  rw [← s] at eq
  exact Or.inl ((sq_eq_sq₀ a.le b.le).mp (mul_right_cancel₀ (pow_ne_zero _ e) eq))

end ModularTime.Gowdy

