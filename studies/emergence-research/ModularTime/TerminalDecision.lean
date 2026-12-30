import ModularTime.PrefixAgreement

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}
  {A : Lab J H} {B : Lab J K}


variable {i j m n : ℕ}

theorem raw_col (A : Lab J H) (p : Policy J n) (h : History n) (i : ℕ) :
    raw A (itinerary p h).reverse i = (2:ℝ)^n • col A p i h := by
  rw [raw_scale,itinerary_length]
  rfl

theorem Moments.visible_top (hm : Moments A B m) (nm : n < m)
    (mn : m-n ≤ n) (a0 : ‖A.g‖ = 1) (b0 : ‖B.g‖ = 1)
    (p : Policy J n) (opt : total n (delta A B p) = limit m n)
    (h : History n) : 0 < ⟪col A p n h,col A p n h⟫_ℝ := by
  have d := mixed_diagonal a0 b0 (hm.trail nm a0 b0 p opt h) mn
  rw [mixed,raw_col,raw_col,List.length_reverse,itinerary_length,Nat.choose_self,Nat.cast_one,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    ← hm.full_gram nm a0 b0 p opt h le_rfl le_rfl] at d
  by_contra! r
  have v := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 2^n by positivity)
    (mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 2^n by positivity) r)
  linarith

theorem Moments.nonconstant (hm : Moments A B m) (nm : n < m)
    (mn : m-n ≤ n) (a0 : ‖A.g‖ = 1) (b0 : ‖B.g‖ = 1)
    (p : Policy J n) (opt : total n (delta A B p) = limit m n)
    (h : History n) : (leaf p h).2.1 ≠ (leaf p h).2.2 := by
  intro u
  have e := hm.exact nm a0 b0 p opt h mn le_rfl
  have f := congrArg (fun x => ⟪col A p n h,x⟫_ℝ) e.1
  have g := congrArg (fun x => ⟪col B p n h,x⟫_ℝ) e.2
  simp only [terminal,if_pos u,LinearMap.smul_apply,LinearMap.id_apply,
    inner_neg_right,real_inner_smul_right] at f g
  rw [← hm.full_gram nm a0 b0 p opt h le_rfl le_rfl,
    ← hm.full_gram nm a0 b0 p opt h le_rfl mn] at g
  linarith [mul_pos (scale_pos mn le_rfl) (hm.visible_top nm mn a0 b0 p opt h)]


end ModularTime.Horizon

