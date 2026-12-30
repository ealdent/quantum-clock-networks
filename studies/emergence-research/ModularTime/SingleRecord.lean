import ModularTime.OneOrder

noncomputable section
namespace ModularTime.Horizon.Single
open Three Real
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}
  {A : Lab J H} {B : Lab J K} {k : ℝ}


theorem branch (i : J × Bool) (x : H) :
    ‖A.ask i.1 i.2 x‖^2 = (⟪x,x⟫_ℝ + ⟪x,R A i x⟫_ℝ)/2 := by
  rw [branches,← real_inner_self_eq_norm_sq]
  change ⟪(1/2:ℝ) • (x + R A i x), (1/2:ℝ) • (x + R A i x)⟫_ℝ = _
  rw [real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,
    inner_add_right,iso,sym]
  ring

theorem norm_word (t : List (J × Bool)) (h : Moments A B (2*t.length-1)) :
    ⟪word A t,word A t⟫_ℝ = ⟪word B t,word B t⟫_ℝ := by
  cases t with
  | nil => exact h [] (by simp)
  | cons i t =>
    have e := (data A B 1 t).actual
    rw [word_cons,word_cons,real_inner_smul_left,real_inner_smul_left,
      real_inner_smul_right,real_inner_smul_right,inner_add_left,inner_add_left,
      inner_add_right,inner_add_right,inner_add_right,inner_add_right,iso,iso,sym,sym,
      e.hit e h i (by simp; omega)]
    have l : ⟪word A t,word A t⟫_ℝ = ⟪word B t,word B t⟫_ℝ :=
      e.both e h [] (by simp; omega)
    rw [l]

def center (A : Lab J H) (k : ℝ) (i : J × Bool) (t : List (J × Bool)) :=
  let w := word A t
  let p := packet A k t
  (⟪w,w⟫_ℝ + ⟪w-p.1,R A i (w+p.1)⟫_ℝ +
    k/(1+k) * ⟪p.1-p.2,R A i (p.1-p.2)⟫_ℝ)/2

/-- The center is determined by the supplied ordered moments. -/
theorem center_eq (t : List (J × Bool)) (i : J × Bool) (k : ℝ)
    (h : Moments A B (2*t.length-1)) : center A k i t = center B k i t := by
  have d := data A B k t
  have s := d.actual.sub d.lo.later.later
  have r := d.hi.sub d.lo.later
  simp only [sub_sub_cancel] at s
  simp only [sub_sub_sub_cancel_left] at r
  unfold center
  dsimp only
  rw [norm_word t h,d.lo.hit (d.actual.add s) h i (by omega),r.hit r h i (by omega)]

theorem expand (i : J × Bool) (t : List (J × Bool)) (hk : 0 < k) :
    ‖A.ask i.1 i.2 (word A t)‖^2 - center A k i t =
    weight A k i (packet A k t)/(1+k)/2 := by
  rw [branch]
  simp only [center,weight,map_sub,map_add,map_smul,inner_sub_left,inner_sub_right,
    inner_add_right,real_inner_smul_right,pair i (word A t) (packet A k t).1,
    pair i (packet A k t).1 (packet A k t).2]
  field_simp
  ring

theorem predict (i : J × Bool) (t : List (J × Bool)) (hg : ‖A.g‖ = 1) (hk : 0 < k) :
    |‖A.ask i.1 i.2 (word A t)‖^2 - center A k i t| ≤
    √(1+k)*((1+k⁻¹)/4)^t.length/2 := by
  rw [expand i t hk,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (bound i t hg hk) (by norm_num)

theorem sharp (p : List (J × Bool)) (i : J × Bool) (hp : 0 < p.length)
    (h : Products A B (2*p.length-1)) (ha : ‖A.g‖ = 1) (hb : ‖B.g‖ = 1) :
    |‖A.ask i.1 i.2 (output A p A.g)‖^2 - ‖B.ask i.1 i.2 (output B p B.g)‖^2| ≤
      √(1+2*(p.length:ℝ)) * ((1+(2*(p.length:ℝ))⁻¹)/4)^p.length := by
  have hk : 0 < 2*(p.length:ℝ) := by positivity
  have da := predict i p.reverse ha hk
  have db := predict i p.reverse hb hk
  rw [center_eq p.reverse i _ (by simpa using h.moments : Moments A B _)] at da
  simp only [word,List.reverse_reverse,List.length_reverse] at da db
  obtain ⟨a,b⟩ := abs_le.mp da
  obtain ⟨c,d⟩ := abs_le.mp db
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end ModularTime.Horizon.Single

