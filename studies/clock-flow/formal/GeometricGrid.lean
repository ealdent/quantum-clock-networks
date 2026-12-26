import ClockFlow.CosineGrid

/-! Positive, exactly geometric moments through any prescribed
finite degree. No quadrature error and no limiting passage. -/
noncomputable section
namespace ClockFlow.Quadrature
open Real Distance Finset Filter Topology
variable {q x : ℝ} {m k : ℕ}

def density (q : ℝ) (m : ℕ) (x : ℝ) :=
  1+∑ j ∈ range m, 2*q^(j+1)*wave (j+1) x

theorem identity (q x : ℝ) (m : ℕ) :
    (1-2*q*x+q^2)*density q m x =
      1-q^2+2*q^(m+2)*wave m x-2*q^(m+1)*wave (m+1) x := by
  induction m with
  | zero => simp [density,wave]; ring
  | succ m ih =>
    have a : density q (m+1) x = density q m x+2*q^(m+1)*wave (m+1) x := by
      rw [density,density,sum_range_succ,add_assoc]
    rw [a,mul_add,ih,wave]
    simp only [pow_succ]
    ring

theorem positive (p : 0 < q) (h : q < 1) (a : 2*q^(m+1) < 1-q) (r : |x| ≤ 1) :
    0 < density q m x := by
  have z : 0 < 1-2*q*x+q^2 := by
    linarith [mul_le_of_le_one_right p.le (abs_le.mp r).2,pow_pos (sub_pos.mpr h) 2]
  apply pos_of_mul_pos_right _ z.le
  rw [identity,pow_succ q (m+1)]
  have t := mul_lt_mul_of_pos_right a (show 0 < 1+q by positivity)
  have e := mul_le_mul_of_nonneg_left (abs_le.mp (bounded r (m+1))).2 (pow_pos p (m+1)).le
  have b := mul_le_mul_of_nonneg_left (abs_le.mp (bounded r m)).1 (mul_pos (pow_pos p (m+1)) p).le
  linarith

theorem many (h : |q| < 1) (K : ℕ) : ∃ m ≥ K, 2*q^(m+1) < 1-q := by
  have a := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h)
  have r : (2:ℝ)*0 < 1-q := by linarith [(abs_lt.mp h).2]
  exact ((eventually_ge_atTop K).and ((a.const_mul 2).eventually (gt_mem_nhds r))).exists

def expect (q : ℝ) (m : ℕ) : (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := mean (m+1) (fun x => density q m x*f x)
  map_add' f g := by simp [mean,mul_add,sum_add_distrib,add_div]
  map_smul' a f := by
    simp only [mean,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_div_assoc,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

theorem eval (q : ℝ) (m : ℕ) (f : ℝ → ℝ) : expect q m f =
    mean (m+1) f + ∑ j ∈ range m, 2*q^(j+1)*mean (m+1) (fun x => wave (j+1) x*f x) := by
  change mean (m+1) (fun x => density q m x*f x) = _
  simp only [mean,density,add_mul,one_mul,sum_mul,sum_add_distrib,add_div,← mul_div_assoc,
    ← sum_div,mul_sum,← mul_assoc]
  rw [sum_comm (s := range (m+1)) (t := range m)]

theorem moments (q : ℝ) (h : k ≤ m) : expect q m (wave k) = q^k := by
  rw [eval]
  cases k with
  | zero =>
    rw [const (by omega),pow_zero]
    have z (j : ℕ) (u : j ∈ range m) : mean (m+1) (fun x => wave (j+1) x * wave 0 x) = 0 := by
      have w := mem_range.mp u
      simpa [wave] using angular (show 0 < j+1 by omega) (show j+1 < 2*(m+1) by omega)
    rw [sum_eq_zero (fun j hj => by rw [z _ hj,mul_zero]),add_zero]
  | succ k =>
    rw [angular (by omega) (by omega),zero_add,sum_eq_single k]
    · rw [cross (by omega),if_pos rfl,if_neg (by omega)]
      ring
    · intro j h' n
      have e := mem_range.mp h'
      rw [cross (by omega),if_neg (by omega),if_neg (by omega)]
      ring
    simp [show k < m by omega]

end ClockFlow.Quadrature
