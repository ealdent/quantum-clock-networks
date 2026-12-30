import ChernFamilyAlgebra

/-! # A family of smooth unit-volume metrics with prescribed Chern density -/
noncomputable section
namespace ADM.Quantum.Chern.Family
open TorusSpace Wheeler ADM.Chern
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1500000

local notation "κ" => algebraMap ℝ R

private theorem eval_real (p : Point) (x : ℝ) : eval p (κ x) = x := rfl
private theorem d_real (i : I) (x : ℝ) : chart.d i (κ x) = 0 := d_const chart i x

/-- The choice of orientation is e = ±1. The frequency stays fixed. -/
def X (b : ℝ) := κ b * cs 0
def Y (b e : ℝ) := κ e * (κ b * sn 0)

theorem radius (b : ℝ) {e : ℝ} (he : e^2 = 1) :
    (X b)^2 + (Y b e)^2 = κ (b^2) := by
  have h : (κ e)^2 = 1 := by rw [← map_pow, he, map_one]
  rw [X, Y, mul_pow, mul_pow, h, one_mul, mul_pow, map_pow]
  rw [← mul_add, add_comm (cs 0 ^ 2), circle, mul_one]

theorem helical_det {a b e : ℝ} (h : a^2-b^2 = 1) (he : e^2 = 1) :
    (κ a)^2 - ((X b)^2 + (Y b e)^2) = 1 := by
  rw [radius b he, ← map_pow, ← map_sub, h, map_one]

theorem admissible_block {a b e : ℝ} (ha : 0 < a) (h : a^2-b^2 = 1) (he : e^2 = 1) :
    Admissible (block (κ a) (X b) (Y b e)) := by
  have hd := helical_det h he
  refine ⟨block_sym _ _ _,?_,?_,?_⟩
  · intro p
    change 0 < eval p 1
    rw [map_one]
    exact one_pos
  · intro p
    have hp := congrArg (eval p) hd
    simp only [map_sub, map_pow, map_add, eval_real, map_one] at hp
    change 0 < eval p (1*(κ a + X b) - 0*0)
    rw [one_mul, zero_mul, sub_zero, map_add, eval_real]
    by_contra! hn
    have hx : a ≤ -eval p (X b) := by linarith
    nlinarith [mul_self_le_mul_self ha.le hx, sq_nonneg (eval p (Y b e))]
  · intro p
    rw [block_det, hd, map_one]
    exact one_pos

private theorem d_X (b : ℝ) {e : ℝ} (he : e^2 = 1) (i : I) :
    chart.d i (X b) = if i = 0 then -(κ e) * Y b e else 0 := by
  have h : (κ e)^2 = 1 := by rw [← map_pow, he, map_one]
  simp only [X, Y, Derivation.leibniz, smul_eq_mul, d_real, d_cs, mul_zero, add_zero]
  split
  · apply eval_ext
    intro p
    have hp := congrArg (eval p) h
    rw [map_pow, map_one] at hp
    simp only [map_mul, map_neg]
    linear_combination (eval p (κ b) * eval p (sn 0)) * hp
  · exact mul_zero _

private theorem d_Y (b e : ℝ) (i : I) :
    chart.d i (Y b e) = if i = 0 then κ e * X b else 0 := by
  simp only [X, Y, Derivation.leibniz, smul_eq_mul, d_real, d_sn, mul_zero, add_zero]
  split <;> simp

/-- The label is constant as a local field on each member of the family.
The scalar is freely prescribed and does not enter the connection. -/
theorem realize (φ : R) {a b e : ℝ} (ha : 0 < a) (h : a^2-b^2 = 1) (he : e^2 = 1) :
    ∃ z : Q, (g z).v = 1 ∧ phi z = φ ∧ region.read z label = κ (e*a*b^2) := by
  let z := config (block (κ a) (X b) (Y b e)) φ (admissible_block ha h he)
  have hq : (g z).q = block (κ a) (X b) (Y b e) := rfl
  have hd := helical_det h he
  have hi : act (block (κ a) (-(X b)) (-(Y b e))) (g z).q = delta :=
    inverse_block hd
  have hb : (g z).b = block (κ a) (-(X b)) (-(Y b e)) := by
    rw [← delta_act (g z).b, ← hi, act_assoc, (g z).reverse, act_delta]
  refine ⟨z,?_,rfl,?_⟩
  · have hv := g_square z
    rw [hq, block_det, hd] at hv
    apply eval_ext
    intro p
    have ev := congrArg (eval p) hv
    rw [map_mul, map_one] at ev
    rw [map_one]
    nlinarith [g_positive z p]
  · have hg : (g z).G = levi chart (g z).q (g z).b := rfl
    have he' : (κ e)^2 = 1 := by rw [← map_pow, he, map_one]
    rw [read_label, hg, hq, hb, density_block chart _ _ _ _ he'
      (fun i => d_real i a) (fun i => d_real i e) (d_X b he) (d_Y b e),
      radius b he, map_mul, map_mul]

#print axioms admissible_block
#print axioms realize
end ADM.Quantum.Chern.Family
