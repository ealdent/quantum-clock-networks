import ModularTime.AreaDilation

/-! If the reciprocal-gain invariant cross moment first differs at order d,
the Gaussian ambiguity cost and the squared binary response difference have
exactly the same critical weight 2d-1. -/
noncomputable section
namespace ModularTime.Gowdy.Dilation
open Real Set Filter Cov
open scoped Topology
set_option maxHeartbeats 950000

variable {x y z : ℕ → ℝ} {p κ A B v w a : ℝ} {d : ℕ}
def discrepancy (p : ℝ) (f g : ℕ → ℝ) :=
  budget p (fun i => (f i-g i)^2)

theorem triangle (hf : discrepancy p z x) (hg : discrepancy p z y) :
    discrepancy p x y := by
  unfold discrepancy budget at *
  apply Summable.of_norm_bounded ((hf.add hg).mul_left 2)
  intro i
  have hi := (rpow_pos_of_pos (tick_pos i) (-p)).le
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hi (sq_nonneg _))]
  linarith only [mul_nonneg hi (sq_nonneg (2*z i-x i-y i))]

def quotient (a b : ℝ) := 6*(25-9*a*b)/((25+9*a^2)*(25+9*b^2))
theorem bit_sub (a b : ℝ) : bit a - bit b = (a-b)*quotient a b := by
  unfold bit quotient
  field_simp
  ring

theorem matched (hx : Tendsto x atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 0))
    (hd : 0 < d) (ha : a ≠ 0)
    (hl : Tendsto (fun i => (x i-y i)/(tick i)^d) atTop (𝓝 a)) (p : ℝ) :
    (domain p (axis ∘ x) (axis ∘ y) ↔ p+1 < 2*(d:ℝ)) ∧
    (discrepancy p (bit ∘ x) (bit ∘ y) ↔ p+1 < 2*(d:ℝ)) := by
  have hd' : 0 < 2*d := Nat.mul_pos (by decide) hd
  have he : Tendsto (fun i => width (x i)) atTop (𝓝 1) := by
    simpa [width] using ((hx.pow 2).const_add 1).sqrt
  have hf : Tendsto (fun i => width (y i)) atTop (𝓝 1) := by
    simpa [width] using ((hy.pow 2).const_add 1).sqrt
  have he' := ((he.mul hf).add_const 1).add (hx.mul hy)
  have hL : Tendsto (fun i => (axis (x i)).loss (axis (y i))/(tick i)^(2*d)) atTop
      (𝓝 (a^2)) := by
    have h := ((hl.pow 2).const_mul 2).div he' (by norm_num)
    rw [show 2*a^2/(1*1+1+0*0) = a^2 by ring] at h
    refine h.congr' (Eventually.of_forall fun i => ?_)
    dsimp only [Pi.div_apply]
    rw [axis_ratio,mul_comm 2 d,pow_mul,div_pow]
    ring
  have hq : Tendsto (fun i => quotient (x i) (y i)) atTop (𝓝 (6/25)) := by
    have hc : Continuous (fun u : ℝ × ℝ => quotient u.1 u.2) :=
      by unfold quotient;fun_prop (disch:=intro u; positivity)
    have h := (hc.tendsto (0,0)).comp (hx.prodMk_nhds hy)
    simpa only [Function.comp_def,show quotient 0 0 = 6/25 by norm_num [quotient]] using h
  have hB : Tendsto (fun i => (bit (x i)-bit (y i))^2/(tick i)^(2*d)) atTop
      (𝓝 ((a*(6/25))^2)) := by
    refine ((hl.mul hq).pow 2).congr' (Eventually.of_forall fun i => ?_)
    dsimp only
    rw [bit_sub,mul_comm 2 d,pow_mul]
    ring
  have haxis := budget.leading (p:=p) hd' (sq_pos_of_ne_zero ha)
    (fun i => Cov.nonneg (axis_ground _) (axis_ground _).phys) hL
  have hbit := budget.leading (p:=p) hd' (sq_pos_of_ne_zero (by positivity : a*(6/25) ≠ 0))
    (fun i => sq_nonneg _) hB
  simpa only [domain,discrepancy,Function.comp_def,Nat.cast_mul,Nat.cast_ofNat] using And.intro haxis hbit

def cross (κ v A : ℝ) := corr κ v A ∘ tick
def models (κ v A : ℝ) := bit ∘ cross κ v A

theorem small_cross (κ v A : ℝ) : Tendsto (cross κ v A) atTop (𝓝 0) := by
  simpa [cross,corr] using small_tick.mul ((limits κ v A).1.comp small_tick)

theorem linear_index (h : A ≠ B) (κ v w p : ℝ) :
    (domain p (axis ∘ cross κ v A) (axis ∘ cross κ w B) ↔ p < 1) ∧
    (discrepancy p (models κ v A) (models κ w B) ↔ p < 1) := by
  have hl : Tendsto (fun i => (cross κ v A i-cross κ w B i)/(tick i)^1)
      atTop (𝓝 (A-B)) := by
    refine (((limits κ v A).1.sub (limits κ w B).1).comp small_tick).congr'
      (Eventually.of_forall fun i => ?_)
    have ht := tick_pos i
    simp only [cross,corr,Function.comp_apply]
    field_simp
  have hm := matched (small_cross κ v A) (small_cross κ w B) (by decide : 0 < 1)
    (sub_ne_zero.mpr h) hl p
  have he : p+1 < 2*((1:ℕ):ℝ) ↔ p < 1 := by push_cast; constructor <;> intro <;> linarith
  rwa [he] at hm

theorem cubic_index (h : cubic κ v A ≠ cubic κ w A) (p : ℝ) :
    (domain p (axis ∘ cross κ v A) (axis ∘ cross κ w A) ↔ p < 5) ∧
    (discrepancy p (models κ v A) (models κ w A) ↔ p < 5) := by
  have hl : Tendsto (fun i => (cross κ v A i-cross κ w A i)/(tick i)^3)
      atTop (𝓝 (cubic κ w A-cubic κ v A)) := by
    refine (((limits κ w A).2.1.sub (limits κ v A).2.1).comp small_tick).congr'
      (Eventually.of_forall fun i => ?_)
    have ht := tick_pos i
    simp only [cross,corr,Function.comp_apply]
    rw [expand,expand]
    field_simp
    ring
  have hm := matched (small_cross κ v A) (small_cross κ w A) (by decide : 0 < 3)
    (sub_ne_zero.mpr h.symm) hl p
  have he : p+1 < 2*((3:ℕ):ℝ) ↔ p < 5 := by push_cast; constructor <;> intro <;> linarith
  rwa [he] at hm

end ModularTime.Gowdy.Dilation
