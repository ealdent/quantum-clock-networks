import ClockFlow.Offsite

/-! Agreement up to the nearest change, for wave filters applied
to the same left preparation. There is no hypothesis of a path graph. -/
noncomputable section
namespace ClockFlow.Local.Law
open Real Module Support Waves
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L : Law E} {S : End ℝ E} {s t : ℝ} {u v : E} {C F : Family E}

def separated (L : Law E) (S : End ℝ E) (t : ℝ) (u : E) :=
  ∀ n : ℕ, ∃ M : L.Weight n, M.G u = u ∧ ∀ v, ‖S v‖ ≤ t*exp (-1)^n*‖M.G v‖

theorem common_test (s0 : 0 < s) (e : S.IsSymmetric) (t0 : 0 ≤ t)
    (away : L.separated S t u) (R : Resolvent C s u v) (T : Resolvent F s u v)
    (q : ∀ n, L.square (R.y n) (R.image n))
    (r : ∀ n, (L.addLocal S e).square (T.y n) (T.image n))
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    inner ℝ (F.op x u) v = inner ℝ (C.op x u) v := by
  apply (even_trace T).agree (even_trace R) _ x hx
  intro z hz
  refine ⟨3*t*‖u‖*‖v‖,fun n => ?_⟩
  obtain ⟨M,a,h⟩ := away n
  have w := offsite M s0 a e t0 h (q n) (r n) (R.solve n) (T.solve n)
  have pos : 0 ≤ sample s n := by unfold sample; positivity
  simp only [Pi.sub_apply,← mul_sub,← inner_sub_left,abs_mul,abs_of_nonneg pos]
  apply (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) pos).trans
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right w (norm_nonneg _)).trans
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hz.1.le n)
    (show 0 ≤ 3*t*‖u‖*‖v‖ by positivity)]

theorem common_vector (s0 : 0 < s) (e : S.IsSymmetric) (t0 : 0 ≤ t)
    (away : L.separated S t u) (R : ∀ v, Resolvent C s u v)
    (T : ∀ v, Resolvent F s u v)
    (q : ∀ v n, L.square ((R v).y n) ((R v).image n))
    (r : ∀ v n, (L.addLocal S e).square ((T v).y n) ((T v).image n))
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    F.op x u = C.op x u := by
  let v := F.op x u-C.op x u
  have h := common_test s0 e t0 away (R v) (T v) (q v) (r v) x hx
  rw [← sub_eq_zero,← inner_sub_left,real_inner_self_eq_norm_sq] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

end ClockFlow.Local.Law
