import ModularTime.LineOrdered

noncomputable section
namespace ModularTime.HiddenLine
open Set Real Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {K X S : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- A projective test on a real Hilbert space, either recorded result. -/
structure Test (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  op : H →L[ℝ] H
  twice : ∀ u, op (op u) = op u
  sym : ∀ x y, ⟪op x,y⟫_ℝ = ⟪x,op y⟫_ℝ

namespace Test

variable (A : Test H)

theorem cancels (x y : H) : ⟪A.op x,y-A.op y⟫_ℝ = 0 := by
  rw [inner_sub_right,A.sym,A.sym x (A.op y),A.twice,sub_self]

theorem energy (x : H) : ‖A.op x‖^2 + ‖x-A.op x‖^2 = ‖x‖^2 := by
  have e := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (A.cancels x x)
  rw [add_sub_cancel] at e
  simpa only [sq] using e.symm

theorem contracts (x : H) : ‖A.op x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith [A.energy x,sq_nonneg ‖x-A.op x‖]

theorem short (x : H) : ‖x-A.op x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith [A.energy x,sq_nonneg ‖A.op x‖]

end Test

/-- The second estimate is the key to a probability bound quadratic in
the amplitude scale. It is imposed only on the distinguished set S. -/
structure Close (S : Set H) (ε : ℝ) (P B : Test H) : Prop where
  keep : ∀ y ∈ S, B.op y ∈ S
  miss : ∀ y ∈ S, y - B.op y ∈ S
  near : ∀ y ∈ S, ‖P.op y-B.op y‖ ≤ ε * ‖y‖
  second : ∀ y ∈ S, ∀ z ∈ S, |⟪y,P.op z-B.op z⟫_ℝ| ≤ 2 * ε^2 * ‖y‖ * ‖z‖

namespace Close
variable {S : Set H} {ε : ℝ} {P B : Test H} (c : Close S ε P B)
include c

theorem transfer (r : H) {y : H} (s : y ∈ S) :
    |⟪P.op r,P.op y-B.op y⟫_ℝ| ≤ ‖r‖ * (ε * ‖y-B.op y‖) := by
  have b := c.near _ (c.miss y s)
  rw [map_sub B.op,B.twice,sub_self,sub_zero] at b
  rw [P.sym,map_sub,P.twice,← map_sub]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))

theorem distance (r : H) {y : H} (s : y ∈ S) (a : ‖y‖ ≤ 1) :
    ‖P.op (r+y)-B.op y‖^2 ≤ ‖r‖^2 - ‖r-P.op r‖^2 +
      ε^2 + 2 * (‖r‖ * (ε * ‖y-B.op y‖)) := by
  have t := c.transfer r s
  have e := pow_le_pow_left₀ (norm_nonneg _) (c.near y s) 2
  rw [mul_pow] at e
  have i : ‖y‖^2 ≤ 1 := by nlinarith [norm_nonneg y]
  rw [map_add,add_sub_assoc,norm_add_sq_real]
  linarith [P.energy r,mul_le_mul_of_nonneg_left i (sq_nonneg ε),le_abs_self ⟪P.op r,P.op y-B.op y⟫_ℝ]

theorem amplitude (k : 0 ≤ ε) (r : H) {y z : H} (s : y ∈ S) (a : ‖y‖ ≤ 1) (t : z ∈ S) (b : ‖z‖ ≤ 1) :
    |⟪P.op (r+y)-B.op y,z⟫_ℝ| ≤ |⟪r,B.op z⟫_ℝ| + 2 * ε^2 +
      ‖r-P.op r‖ * ε + ‖r‖ * (ε * ‖z-B.op z‖) := by
  have q : |⟪y,P.op z-B.op z⟫_ℝ| ≤ 2 * ε^2 :=
    (c.second y s z t).trans (by
      calc
        _ ≤ 2 * ε^2 * ‖y‖ := mul_le_of_le_one_right (by positivity) b
        _ ≤ _ := mul_le_of_le_one_right (by positivity) a)
  have p : |⟪r-P.op r,P.op z-B.op z⟫_ℝ| ≤ ‖r-P.op r‖ * ε := by
    have n := c.near z t
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (n.trans
      (mul_le_of_le_one_right k b)) (norm_nonneg _))
  rw [show ⟪P.op (r+y)-B.op y,z⟫_ℝ = ⟪r,B.op z⟫_ℝ + ⟪y,P.op z-B.op z⟫_ℝ +
      ⟪r-P.op r,P.op z-B.op z⟫_ℝ + ⟪P.op r,P.op z-B.op z⟫_ℝ by
        rw [inner_sub_left,P.sym,B.sym,inner_add_left,inner_sub_left]
        simp only [inner_sub_right];ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl q)) p)) (c.transfer r t))

end Close

end ModularTime.HiddenLine

