import ClockFlow.Residual

/-! Reflections of any fixed one-sided relation become redundant
in the degree-n paired problem as n grows. -/
noncomputable section
namespace ClockFlow.Prediction.Mirror
open Real Module Submodule Filter Topology
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {q : ℝ} (H : Mirror E ι q)

def testMap (n : ℕ) : End ℝ E :=
  (H.tests n)ᗮ.starProjection.toLinearMap.comp (H.reflect n)

theorem test_bound (n : ℕ) (x : E) : ‖H.testMap n x‖ ≤ 2*‖x‖ :=
  (norm_starProjection_apply_le _ _).trans (H.bound n x)

theorem eval (i : ι) (n j : ℕ) (h : j ≤ n) :
    H.testMap n (H.v i j) = weight q n j • H.best n i := by
  have e : H.relation n i j ∈ H.tests n := subset_span ⟨i,j,h,rfl⟩
  have t := ((H.tests n)ᗮ.starProjection_apply_eq_zero_iff).mpr
    ((H.tests n).le_orthogonal_orthogonal e)
  rw [relation,map_sub,map_smul,sub_eq_zero] at t
  exact t

theorem small_dif (i : ι) (n j : ℕ) (h : j ≤ n) :
    ‖H.testMap n (H.dif i j)‖ ≤ q^n * (2*‖H.v i 0‖) := by
  rw [dif,map_sub,map_smul,H.eval i n j h,H.eval i n 0 (Nat.zero_le _),
    smul_smul,← sub_smul,norm_smul,Real.norm_eq_abs,weight,weight,pow_zero,Nat.sub_zero]
  have p := H.pos
  have k : |q^j+q^(2*n-j) - q^j*(1+q^(2*n))| ≤ q^n := by
    have b := pow_le_pow_of_le_one p.le H.small.le (show 2*n-j ≤ j+2*n by omega)
    rw [pow_add] at b
    have y := pow_le_pow_of_le_one p.le H.small.le (show n ≤ 2*n-j by omega)
    exact abs_le.mpr (by constructor <;> nlinarith [pow_pos p n,mul_pos (pow_pos p j) (pow_pos p (2*n))])
  exact mul_le_mul k (H.price _ _) (norm_nonneg _) (pow_pos p _).le

theorem gone (i : ι) (j : ℕ) :
    Tendsto (fun n => H.testMap n (H.dif i j)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun n : ℕ => q^n*(2*‖H.v i 0‖))
  · filter_upwards [eventually_ge_atTop j] with n h
    exact H.small_dif i n j h
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one H.pos.le H.small).mul_const (2*‖H.v i 0‖)

theorem span_gone {x : E} (h : x ∈ H.constraints) :
    Tendsto (fun n => H.testMap n x) atTop (𝓝 0) := by
  rw [constraints] at h
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,j,rfl⟩ := hu
    exact H.gone i j
  | zero => simp
  | add u v _ _ k l => simpa using k.add l
  | smul c u _ k => simpa using k.const_smul c

end ClockFlow.Prediction.Mirror
