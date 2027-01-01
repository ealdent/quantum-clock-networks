import SplitFlatKinMode

/-! # Centered on-site pairs as vacuum second derivatives -/
noncomputable section
namespace ADM.Split.FlatPair.Kin
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped ComplexConjugate
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}


def diff (x : Cell n) (a : Vec ℝ) : Repeat.End →ₗ[ℂ] Repeat.End :=
  Repeat.act (mode x a false) + Complex.I • Repeat.act (mode x a true)

theorem diff_eq (x : Cell n) (a : Vec ℝ) (X : Repeat.End) :
    diff x a X = Repeat.act (mode x a false) X + Complex.I • Repeat.act (mode x a true) X := rfl

private theorem product (x : Cell n) (a : Vec ℝ) (X Y : Repeat.End) :
    diff x a (X * Y) = diff x a X * Y + X * diff x a Y := by
  simp only [diff_eq, act_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add]
  abel

private theorem unit (x : Cell n) (a : Vec ℝ) : diff x a 1 = 0 := by
  rw [diff_eq, act_right, act_right, smul_zero, add_zero]

private theorem delta_mode (x y : Cell n) (a b : Vec ℝ) :
    diff x a (mode y b false) =
      (-Complex.I * (if x = y then (count n:ℂ) * pair a b else 0)) • (1 : Repeat.End) := by
  rw [diff_eq, qq, pq, zero_add, smul_smul]
  congr 1
  split <;> ring

private theorem vac_diff (x : Cell n) (a : Vec ℝ) (X : Repeat.End) :
    vacuum (diff x a X) = (-2 * Complex.I) * vacuum (mode x a false * X) := by
  rw [diff_eq, map_add, map_smul, act_def, act_def, map_smul, map_smul, map_sub, map_sub]
  simp only [smul_eq_mul, vact, Module.End.mul_apply, ← symmetric, mode_vac, map_smul,
    Grid.gram_smul_left, Grid.gram_smul_right, Complex.conj_I]
  linear_combination Complex.I * (Grid.gram (mode x a false 1) (X 1) +
    Grid.gram 1 (X (mode x a false 1))) * Complex.I_sq

def square (x : Cell n) (a : Vec ℝ) : Repeat.End :=
  mode x a false * mode x a false - ((count n : ℂ) * pair a a / 2) • (1 : Repeat.End)

theorem square_read (x : Cell n) (a : Vec ℝ) (X : Repeat.End) :
    Grid.gram (square x a 1) (X 1) = vacuum (square x a * X) := by
  simp only [square, vact, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, ← Finite.realizes.inner, map_sub, map_smul, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal]
  simp only [Finite.realizes.inner, symmetric]

theorem ward (x : Cell n) (a : Vec ℝ) (X : Repeat.End) :
    vacuum (diff x a (diff x a X)) = -4 * Grid.gram (square x a 1) (X 1) := by
  have h := vac_diff x a (mode x a false * X)
  rw [product, delta_mode, if_pos rfl, smul_mul_assoc, one_mul, map_add, map_smul, smul_eq_mul] at h
  rw [vac_diff, square_read, square, sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul,
    smul_eq_mul, mul_assoc (mode x a false)]
  linear_combination (-2 * Complex.I) * h -
    (2 * (count n : ℂ) * pair a a * vacuum X -
      4 * vacuum (mode x a false * (mode x a false * X))) * Complex.I_sq

theorem square_zero (x : Cell n) (a : Vec ℝ) : Grid.gram (square x a 1) 1 = 0 := by
  have hw := ward x a 1
  rw [unit, map_zero, map_zero, Module.End.one_apply, eq_comm, mul_eq_zero] at hw
  exact hw.resolve_left (by norm_num)

theorem square_gram (x y : Cell n) (a b : Vec ℝ) :
    Grid.gram (square x a 1) (square y b 1) =
      if x = y then ((count n:ℂ) * pair a b)^2 / 2 else 0 := by
  have hw := ward x a (square y b)
  have hu : vacuum (1 : Repeat.End) = 1 := by
    rw [vact, Module.End.one_apply, Grid.gram_unit, MvPolynomial.coeff_zero_one]
  conv_lhs at hw =>
    rw [square, map_sub, map_smul, unit, smul_zero, sub_zero, product, delta_mode,
      smul_mul_assoc, one_mul, mul_smul_comm, mul_one, map_add, map_smul, delta_mode,
      smul_smul, map_add, map_smul, hu, smul_eq_mul]
  split <;> rename_i h
  · rw [if_pos h] at hw
    linear_combination (1/4) * hw - ((count n : ℂ) * pair a b)^2 / 2 * Complex.I_sq
  rw [if_neg h] at hw
  linear_combination (1/4) * hw

#print axioms diff
#print axioms diff_eq
#print axioms square
#print axioms square_read
#print axioms ward
#print axioms square_zero
#print axioms square_gram

end ADM.Split.FlatPair.Kin
