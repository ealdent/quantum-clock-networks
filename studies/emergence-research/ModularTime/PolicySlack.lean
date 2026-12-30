import ModularTime.ExtremalRow

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}
  {A : Lab J H} {B : Lab J K}


variable {n m k : ℕ}

def squareError (A : Lab J H) (p : Policy J n) (s t : Finset ℕ) (a b : ℕ → ℝ)
    (c : ℝ) (h : History n) :=
  ‖combo A p s a h - c • terminal A (leaf p h) (combo A p t b h)‖^2

theorem slack (a0 : ‖A.g‖ = 1) (p : Policy J n) (s t : Finset ℕ)
    (a b : ℕ → ℝ) {c : ℝ} (hc : c^2 = 1) :
    ∑ h, squareError A p s t a b c h =
      cost n s a + cost n t b - 2*c*(∑ i ∈ s, ∑ j ∈ t, a i * b j * block A p i j) := by
  rw [block_sum,← orthogonal a0 p,← orthogonal a0 p,Finset.mul_sum,
    ← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro h _
  rw [squareError,norm_sub_sq_real]
  simp only [← real_inner_self_eq_norm_sq,
    real_inner_smul_left,real_inner_smul_right,terminal_norm]
  linear_combination ⟪combo A p t b h,combo A p t b h⟫_ℝ * hc

theorem full_budget (a0 : ‖A.g‖ = 1) (b0 : ‖B.g‖ = 1) (p : Policy J n)
    (s t : Finset ℕ) (a b : ℕ → ℝ)
    (c : cost n s a = cost n t b)
    (eq : (∑ i ∈ s, ∑ j ∈ t, a i * b j * delta A B p i j) = cost n t b)
    (h : History n) :
    combo A p s a h = terminal A (leaf p h) (combo A p t b h) ∧
    combo B p s a h = - terminal B (leaf p h) (combo B p t b h) := by
  have w : ∑ v, (squareError A p s t a b 1 v + squareError B p s t a b (-1) v) = 0 := by
    rw [sum_add_distrib,slack a0 p _ _ _ _ (by norm_num),slack b0 p _ _ _ _ (by norm_num)]
    simp only [delta,← mul_div_assoc,mul_sub,← sum_div,sum_sub_distrib] at eq
    linarith
  have u := sum_eq_zero_iff_of_nonneg (fun v _ => show
    0 ≤ squareError A p s t a b 1 v + squareError B p s t a b (-1) v from
      add_nonneg (sq_nonneg _) (sq_nonneg _)) |>.mp w h (mem_univ h)
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)] at u
  simpa only [squareError,sq_eq_zero_iff,norm_eq_zero,one_smul,neg_smul,sub_eq_zero] using u


end ModularTime.Horizon

