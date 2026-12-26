import ClockFlow.WeakSamples

/-! Control both components of the response beyond a cut. The second
derivative acts only on a resolvent vector, never on a cutoff. -/
noncomputable section
namespace ClockFlow.Local.Law
open Real Module Support
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Law E} {t s : ℝ} {n : ℕ}

theorem Weight.energy_bound (M : L.Weight t) (x y : L.dom) (d : (y:E) = L.D x) :
    ‖L.D (M.push x)‖^2 - t^2*‖M.G x‖^2 ≤ inner ℝ (M.G x) (M.G (L.D y)) := by
  have k : inner ℝ (M.G x) (M.G (L.D y)) =
      inner ℝ (L.D (M.push (M.push x))) (y:E) := by rw [L.herm,← M.symm]; rfl
  rw [k,M.second,M.symm,d,M.first,Weight.cross]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (M.small _) 2) (sq_nonneg _)) _

theorem weighted (M : L.Weight n) (p : 0 < s) (x y : L.dom) (u : E) (a : M.G u = u)
    (d : (y:E) = L.D x) (q : L.D y+(sample s n^2-s^2) • (x:E) = u) :
    sample s n * ‖M.G x‖ ≤ ‖u‖ ∧ ‖M.G (L.D x)‖ ≤ 2*‖u‖ := by
  have b := on_left M p a (show L.square x (L.D y) from ⟨x,y,rfl,d,rfl⟩) q
  refine ⟨b,?_⟩
  have e := congrArg M.G q
  rw [map_add,map_smul,a] at e
  have h := real_inner_le_norm (M.G x) u
  conv_lhs at h => rw [← e,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have r : ‖M.G x‖ ≤ ‖u‖ := le_trans
    (le_mul_of_one_le_left (norm_nonneg _) (by unfold sample; linarith [Nat.cast_nonneg (α := ℝ) n])) b
  have k : ‖L.D (M.push x)‖ ≤ ‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have z : 0 ≤ sample s n^2-s^2-(n:ℝ)^2 :=
      (by unfold sample; positivity : 0 ≤ sample s n).trans (high p n)
    nlinarith only [h,M.energy_bound x y d,mul_le_mul_of_nonneg_right r (norm_nonneg u),
      mul_nonneg z (sq_nonneg ‖M.G x‖)]
  rw [M.first]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),two_mul]
  exact add_le_add k ((mul_le_mul_of_nonneg_left (M.small _) (Nat.cast_nonneg n)).trans
    ((mul_le_mul_of_nonneg_right (by unfold sample; linarith : (n:ℝ) ≤ sample s n)
      (norm_nonneg _)).trans b))

end ClockFlow.Local.Law
