import ClockFlow.Response

/-! Dimension-independent certificate for a single simultaneous reading.
The conservative threshold uses only the smallest normalized strength.
No enumerative uniqueness assumption occurs in the proof. -/
noncomputable section
namespace ClockFlow.Envelope
open Finset Complex
variable {P : Type*} [Fintype P] {r : P → ℝ} {S : Matrix P P ℝ} {x : P → ℂ}

theorem real_margin (h : Safe r) (s : Census.Signs S) (v : Responds r S x) (i : P) :
    4*r i*(1-(x i).re) ≤ limit r univ - reading r x := by
  classical
  have b := vertex_bound h s (x + Pi.single i (-2)) i
  rw [bump v s] at b
  unfold vertexFee at b
  norm_num [sq] at b
  have e := mul_le_mul_of_nonneg_left (neg_le_abs ((x i).re + -2)) (h.positive i).le
  simp only [← sub_eq_add_neg] at e b
  linarith

theorem orientation_margin (h : Safe r) (s : Census.Signs S) (v : Responds r S x)
    {i j : P} (ij : S i j = 1) (wrong : wedge (x i) (x j) ≤ 0) :
    r i ^ 2 * r j * (x i).re ^ 2 ≤ limit r univ - reading r x := by
  classical
  have ne : i ≠ j := by rintro rfl; rw [s.diag] at ij; norm_num at ij
  let a := r i * (x i).re
  let u := -I * (a : ℂ)
  have b := edge_bound h s (x + Pi.single j u) i j
  rw [bump v s] at b
  unfold edgeFee at b
  simp only [ij, one_mul, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne ne, add_zero] at b
  have wz : wedge (x i) (x j + u) = wedge (x i) (x j) - r i * (x i).re ^ 2 := by
    simp [wedge, u, a]
    ring
  have su : sq u = r i ^ 2 * (x i).re ^ 2 := by simp [sq,u,a,mul_pow]
  have z := mul_nonneg (h.positive i).le (sq_nonneg (x i).re)
  rw [wz, abs_of_nonpos (sub_nonpos.mpr (wrong.trans z)), su] at b
  have f := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (h.positive i).le (h.positive j).le) wrong
  linarith

variable {m : ℝ}

theorem positive_re (h : Safe r) (s : Census.Signs S) (v : Responds r S x)
    (hm : 0 < m) (small : m ≤ 1) (floor : ∀ i, m ≤ r i)
    (near : limit r univ - reading r x < m^3/4) (i : P) :
    1/2 < (x i).re := by
  have m3 : m^3 ≤ m := by exact pow_le_of_le_one hm.le small (by decide)
  have a := real_margin h s v i
  by_contra! b
  have e := mul_le_mul_of_nonneg_left b (h.positive i).le
  linarith [floor i]

theorem slopes (h : Safe r) (s : Census.Signs S) (v : Responds r S x)
    (hm : 0 < m) (small : m ≤ 1) (floor : ∀ i, m ≤ r i)
    (near : limit r univ - reading r x < m^3/4)
    {i j : P} (ij : S i j = 1) : (x i).im / (x i).re < (x j).im / (x j).re := by
  have p := positive_re h s v hm small floor near
  rw [div_lt_div_iff₀ (by linarith [p i] : 0 < (x i).re)
    (by linarith [p j] : 0 < (x j).re)]
  by_contra! bad
  have w : wedge (x i) (x j) ≤ 0 := by unfold wedge; linarith
  have e := orientation_margin h s v ij w
  have lo : m^3/4 ≤ r i^2 * r j * (x i).re^2 := by
    have t : m^2 ≤ r i^2 := pow_le_pow_left₀ hm.le (floor i) 2
    have a : (1/2 : ℝ)^2 ≤ (x i).re^2 := pow_le_pow_left₀ (by norm_num) (p i).le 2
    calc
      m^3/4 = m^2 * m * (1/2:ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul t (floor j) hm.le (sq_nonneg _))
        a (sq_nonneg _) (mul_nonneg (sq_nonneg _) (h.positive j).le)
  exact (not_le_of_gt near) (lo.trans e)

theorem one_reading (h : Safe r) (s : Census.Signs S) (v : Responds r S x)
    (hm : 0 < m) (small : m ≤ 1) (floor : ∀ i, m ≤ r i)
    (near : limit r univ - reading r x < m^3/4)
    {c : ℂ} (nc : c ≠ 0) :
    ∃ l, Line (Matrix.of fun i j => (S i j : ℂ)*c) c l := by
  classical
  apply Census.line_of_bulk s nc
  apply (Census.exact_iff s).mpr
  have p := @slopes P _ r S x m h s v hm small floor near
  intro i j k a b d
  exact (lt_asymm (p a)) (lt_trans (p b) (p d))

end ClockFlow.Envelope
