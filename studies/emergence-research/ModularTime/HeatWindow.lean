import ModularTime.HeatKernel

/-! Window weights. A dilation beyond each endpoint exactly conserves
the integral of the comparison function. -/
namespace ModularTime.Heat
open Real Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section

open Set
variable {a : ℝ}

def tail (a : ℝ) := (Ioi (0:ℝ)).indicator (fun x => √2 * G a x)
def window (a x : ℝ) :=
  (Icc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) x + tail a (-x) + tail a (x-1)
def far (a t : ℝ) := (Ioi (0:ℝ)).indicator (fun x => G (2*a) (x+t))
def change (a t x : ℝ) := far a t (x/√2)/√2 - far a t x
def major (a t x : ℝ) :=
  G (2*a) (x-t) + change a t (-x) + change a (1-t) (x-1)

theorem tail_int (ha : 0 < a) : Integrable (tail a) :=
  ((G_int ha).const_mul _).indicator measurableSet_Ioi

theorem tail_mass (a : ℝ) : ∫ x, tail a x = √2 * (mass a/2) := by
  rw [tail,integral_indicator measurableSet_Ioi,integral_const_mul]
  exact congrArg (√2 * ·) (integral_gaussian_Ioi a)

theorem core_int : Integrable ((Icc (0:ℝ) 1).indicator fun _ => (1:ℝ)) :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (by simp : volume (Icc (0:ℝ) 1) ≠ ⊤))

theorem window_int (ha : 0 < a) : Integrable (window a) :=
  (core_int.add (tail_int ha).comp_neg).add ((tail_int ha).comp_sub_right 1)

theorem window_mass (ha : 0 < a) : ∫ x, window a x = 1 + √2 * mass a := by
  unfold window
  have m : Integrable (fun x => (Icc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) x + tail a (-x)) :=
    core_int.add (tail_int ha).comp_neg
  rw [integral_add m ((tail_int ha).comp_sub_right 1),
    integral_add core_int (tail_int ha).comp_neg,integral_neg_eq_self,integral_sub_right_eq_self,
    tail_mass,integral_indicator measurableSet_Icc,setIntegral_const]
  simp [Measure.real]
  ring

theorem far_int (ha : 0 < a) (t) : Integrable (far a t) :=
  ((G_int (by positivity : 0 < 2*a)).comp_add_right t).indicator measurableSet_Ioi

theorem change_int (ha : 0 < a) (t) : Integrable (change a t) :=
  (((far_int ha t).comp_div (by positivity : √2 ≠ 0)).div_const _).sub (far_int ha t)

theorem change_zero (ha : 0 < a) (t) : ∫ x, change a t x = 0 := by
  unfold change
  rw [integral_sub (((far_int ha t).comp_div (by positivity : √2 ≠ 0)).div_const _)
    (far_int ha t),integral_div,Measure.integral_comp_div,
    abs_of_pos (by positivity : 0 < √2),smul_eq_mul,mul_div_cancel_left₀ _ (by positivity),
    sub_self]

theorem major_int (ha : 0 < a) (t) : Integrable (major a t) :=
  ((G_shift (by positivity : 0 < 2*a) t).add (change_int ha t).comp_neg).add
    ((change_int ha (1-t)).comp_sub_right 1)

theorem major_mass (ha : 0 < a) (t) : ∫ x, major a t x = mass (2*a) := by
  have q := G_shift (by positivity : 0 < 2*a) t
  unfold major
  have m : Integrable (fun x => G (2*a) (x-t) + change a t (-x)) :=
    q.add (change_int ha t).comp_neg
  rw [integral_add m ((change_int ha (1-t)).comp_sub_right 1),
    integral_add q (change_int ha t).comp_neg,integral_neg_eq_self,integral_sub_right_eq_self (change a (1-t)),
    change_zero ha,change_zero ha,G_shift_mass,add_zero,add_zero]

theorem zero {x : ℝ} (h : x ≤ 0) (a t) : tail a x = 0 ∧ change a t x = 0 := by
  have n := div_nonpos_of_nonpos_of_nonneg h (Real.sqrt_nonneg 2)
  simp [tail,far,change,not_lt.mpr h,not_lt.mpr n]

theorem edge {x : ℝ} (h : 0 < x) (a t) :
    tail a x = √2 * G a x ∧
    G (2*a) (x+t) + change a t x = G (2*a) (x/√2+t)/√2 := by
  simp [tail,far,change,h,div_pos h (by positivity : 0 < √2)]

theorem grow (ha : 0 < a) {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    G (2*a) (x+t) ≤ √2 * G a x * (G (2*a) (x/√2+t)/√2) := by
  rw [show √2 * G a x * (G (2*a) (x/√2+t)/√2) =
    G a x * G (2*a) (x/√2+t) by field_simp]
  unfold G
  rw [← Real.exp_add,exp_le_exp]
  have s : (x/√2)^2 = x^2/2 := by rw [div_pow,Real.sq_sqrt (by norm_num)]
  have u : x/√2 ≤ x := div_le_self hx.le (Real.one_le_sqrt.mpr (by norm_num))
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u ht) ha.le,
    congrArg (a * ·) s]

theorem factorization (ha : 0 < a) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) :
    0 < window a x ∧ G a (x-t)^2 ≤ window a x * major a t x := by
  rw [G_sq]
  unfold window major
  rcases lt_or_ge x 0 with u|u
  · obtain ⟨p,q⟩ := edge (neg_pos.mpr u) a t
    obtain ⟨b,c⟩ := zero (by linarith : x-1 ≤ 0) a (1-t)
    rw [indicator_of_notMem (show x ∉ Icc (0:ℝ) 1 from fun m => u.not_ge m.1),
      zero_add,p,b,c,add_zero,add_zero,show x-t = -(-x+t) by ring,G_neg (2*a),q]
    exact ⟨mul_pos (by positivity) (G_pos _ _),grow ha (neg_pos.mpr u) ht.1⟩
  obtain ⟨b,c⟩ := zero (neg_nonpos.mpr u) a t
  rw [b,c,add_zero,add_zero]
  rcases le_or_gt x 1 with v|v
  · obtain ⟨p,q⟩ := zero (sub_nonpos.mpr v) a (1-t)
    rw [indicator_of_mem (show x ∈ Icc (0:ℝ) 1 from ⟨u,v⟩),p,q,add_zero,add_zero,one_mul]
    exact ⟨one_pos,le_rfl⟩
  obtain ⟨p,q⟩ := edge (sub_pos.mpr v) a (1-t)
  rw [indicator_of_notMem (show x ∉ Icc (0:ℝ) 1 from fun m => v.not_ge m.2),zero_add,p,
    show x-t = x-1+(1-t) by ring,q]
  exact ⟨mul_pos (by positivity) (G_pos _ _),grow ha (sub_pos.mpr v) (sub_nonneg.mpr ht.2)⟩

end
end ModularTime.Heat
