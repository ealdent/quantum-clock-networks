import ModularTime.SingleRecord

noncomputable section
namespace ModularTime.Horizon.Single
open Three Real
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}
  {A : Lab J H} {B : Lab J K} {k : ℝ}


variable {p : ℝ} {i j : J}

theorem lower_pair (h : ‖A.g‖ = 1)
    (hi : ⟪A.g,A.P i A.g⟫_ℝ = p) (hj : ⟪A.g,A.P j A.g⟫_ℝ = p) :
    p*(2*p-1) ≤ ⟪A.P i A.g,A.P j A.g⟫_ℝ := by
  have e := real_inner_self_nonneg (x := A.P i A.g + A.P j A.g - (2*p) • A.g)
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    inner_add_left,inner_add_right,real_inner_comm (A.P i A.g) (A.P j A.g),
    A.idemp,A.sym,hi,hj,map_smul] at e
  rw [real_inner_self_eq_norm_sq,h] at e
  rw [A.sym]
  linarith

theorem lower_prob (h : ‖A.g‖ = 1)
    (hi : ⟪A.g,A.P i A.g⟫_ℝ = p) (hj : ⟪A.g,A.P j A.g⟫_ℝ = p) :
    p * (max 0 (2*p-1))^2 ≤ ‖A.P j (A.P i A.g)‖^2 := by
  rcases le_total (2*p-1) 0 with d | d
  · rw [max_eq_left d]
    simp
  rw [max_eq_right d]
  have f := shifted (A.P j A.g) (A.P j (A.P i A.g)) (2*p-1)
  rw [real_inner_comm (A.P j (A.P i A.g)) (A.P j A.g),
    A.idemp,A.idemp,hj,real_inner_self_eq_norm_sq] at f
  linarith [mul_le_mul_of_nonneg_left (lower_pair h hi hj) d]

theorem upper_prob (hi : ⟪A.g,A.P i A.g⟫_ℝ = p) (j : J) :
    ‖A.P j (A.P i A.g)‖^2 ≤ p := by
  have f := real_inner_self_nonneg (x := A.P i A.g - A.P j (A.P i A.g))
  rw [inner_sub_left,inner_sub_right,inner_sub_right,A.idemp,hi,A.sym j,A.idemp] at f
  rw [← real_inner_self_eq_norm_sq,A.idemp]
  linarith

theorem small (p : ℝ) : p - p * (max 0 (2*p-1))^2 ≤ 16/27 := by
  rcases le_total (2*p-1) 0 with d | d
  · rw [max_eq_left d]
    linarith
  rw [max_eq_right d]
  nlinarith [mul_nonneg (sq_nonneg (p-2/3)) (show 0 ≤ p+1/3 by linarith)]

theorem one (ha : ‖A.g‖ = 1) (hb : ‖B.g‖ = 1)
    (ai : ⟪A.g,A.P i A.g⟫_ℝ = p) (aj : ⟪A.g,A.P j A.g⟫_ℝ = p)
    (bi : ⟪B.g,B.P i B.g⟫_ℝ = p) (bj : ⟪B.g,B.P j B.g⟫_ℝ = p) :
    |‖A.P j (A.P i A.g)‖^2 - ‖B.P j (B.P i B.g)‖^2| ≤ 16/27 := by
  have h1 := upper_prob ai j
  have h2 := upper_prob bi j
  have r := small p
  exact abs_le.mpr ⟨by linarith [lower_prob ha ai aj],by linarith [lower_prob hb bi bj]⟩

end ModularTime.Horizon.Single

