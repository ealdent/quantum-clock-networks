import ModularTime.Swap

/-! A signed decision made from a quantum output and two labels.
For a measurement made before the labels arrive, embed the output in
the direct sum of square-root effect spaces, and take T to be a diagonal
sign in that space. The bound needs no compatibility of the T's. -/
namespace ModularTime.Swap
open Real Finset
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def common (x a b w : V) (k : Outcome) :=
  (bit k.1 * bit k.2) • x + bit k.2 • a + bit k.1 • b + w

def plus (A B : V →ₗ[ℝ] V) (x : V) := (1/2:ℝ) • (B (A x) + A (B x))
def minus (A B : V →ₗ[ℝ] V) (x : V) := (1/2:ℝ) • (B (A x) - A (B x))

theorem expanded (A B : V →ₗ[ℝ] V) (x : V) (k : Outcome) :
    let D := common x (A x) (B x) (plus A B x) k
    let c := minus A B x
    test B k.2 (test A k.1 x) = (bit k.1 * bit k.2 / 4) • (D+c) ∧
    test A k.1 (test B k.2 x) = (bit k.1 * bit k.2 / 4) • (D-c) := by
  obtain ⟨i,j⟩ := k
  cases i <;> cases j <;> constructor <;>
    simp only [test, common, plus, minus, bit, Bool.false_eq_true, if_false, if_true,
      map_add, map_smul] <;> module

theorem budget (A B : V →ₗ[ℝ] V) (x : V)
    (a : ∀ y, ‖A y‖ = ‖y‖) (b : ∀ y, ‖B y‖ = ‖y‖) :
    ‖plus A B x‖^2 + ‖minus A B x‖^2 = ‖x‖^2 := by
  simp only [plus, minus, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    norm_add_sq_real, norm_sub_sq_real, a, b]
  ring

theorem common_sum (x a b w : V) :
    ∑ k, ‖common x a b w k‖^2 = 4*(‖x‖^2+‖a‖^2+‖b‖^2+‖w‖^2) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, common, bit, Bool.false_eq_true,
    if_false, if_true, one_mul, mul_one, neg_mul_neg, one_smul, neg_smul, norm_add_sq_real,
    norm_neg, inner_add_left, inner_neg_left, inner_neg_right]
  ring

def bias (D : Outcome → V) (c : V) (T : Outcome → V → V) : ℝ :=
  (∑ k, inner ℝ (D k) (T k c)) / 8

def mismatch (D : Outcome → V) (c : V) (T : Outcome → V → V) : ℝ :=
  ∑ k, ‖D k - √3 • T k c‖^2

theorem identity (x a b w c : V) (T : Outcome → V → V)
    (hx : ‖x‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : ‖w‖^2 + ‖c‖^2 = 1) (iso : ∀ k, ‖T k c‖ = ‖c‖) :
    24 - 16*√3*bias (common x a b w) c T =
      mismatch (common x a b w) c T + 8*‖w‖^2 := by
  unfold mismatch bias
  simp only [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, sq_sqrt (by norm_num : (0:ℝ) ≤ 3), iso, sum_add_distrib,
    sum_sub_distrib, ← mul_sum, common_sum, hx, ha, hb]
  rw [sum_const]
  norm_num [Outcome]
  linarith only [h]

theorem exact_bound (x a b w c : V) (T : Outcome → V → V)
    (hx : ‖x‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : ‖w‖^2 + ‖c‖^2 = 1) (iso : ∀ k, ‖T k c‖ = ‖c‖) :
    let D := common x a b w
    bias D c T ≤ √3 / 2 ∧
    (bias D c T = √3 / 2 ↔ w = 0 ∧ ∀ k, D k = √3 • T k c) := by
  let D := common x a b w
  have eq : 16*√3*(√3/2 - bias D c T) = mismatch D c T + 8*‖w‖^2 := by
    unfold D
    linarith only [identity x a b w c T hx ha hb h iso, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have pos : 0 < (16:ℝ)*√3 := by positivity
  have p : 0 ≤ mismatch D c T := sum_nonneg fun _ _ => sq_nonneg _
  have m : 0 ≤ 8*‖w‖^2 := by positivity
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right ((add_nonneg p m).trans eq.ge) pos), ?_⟩
  constructor
  · intro hit
    change bias D c T = _ at hit
    rw [hit, sub_self, mul_zero] at eq
    have zero : mismatch D c T = 0 := by linarith
    have a0 : ‖w‖^2 = 0 := by linarith
    refine ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp a0), fun k => ?_⟩
    have z := (sum_eq_zero_iff_of_nonneg (fun i _ =>
      sq_nonneg ‖D i - √3 • T i c‖)).mp zero k (mem_univ k)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp z))
  · rintro ⟨z,k⟩
    have zero : mismatch D c T = 0 := by
      exact sum_eq_zero fun i _ => by rw [show D i = _ from k i,sub_self,norm_zero]; norm_num
    rw [zero, show ‖w‖ = 0 from norm_eq_zero.mpr z] at eq
    exact (sub_eq_zero.mp ((mul_eq_zero.mp (by simpa using eq :
      16*√3*(√3/2 - bias D c T) = 0)).resolve_left pos.ne')).symm

end
end ModularTime.Swap
