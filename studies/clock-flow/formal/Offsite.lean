import ClockFlow.FormChange

/-! An edit supported behind a barrier of length one changes the
resolvent vector by at most an exponentially small amount. -/
noncomputable section
namespace ClockFlow.Local.Law
open Real Module Support
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Law E} {S : End ℝ E} {s t : ℝ} {n : ℕ} {u x y h k : E}

theorem test_input (M : L.Weight n) (p : 0 < s) (a : M.G u = u)
    (q : L.square x h) (e : h+(sample s n^2-s^2) • x = u) :
    ∃ w : L.dom, (w:E) = x ∧ L.weak (sample s n^2-s^2) u w ∧
      sample s n * ‖M.G w‖ ≤ ‖u‖ ∧ ‖M.G (L.D w)‖ ≤ 2*‖u‖ := by
  obtain ⟨v,z,rfl,d,rfl⟩ := q
  refine ⟨v,rfl,?_,weighted M p v z u a d e⟩
  intro w
  rw [← e,inner_add_right,real_inner_smul_right,← d,L.herm]

theorem offsite (M : L.Weight n) (p : 0 < s) (a : M.G u = u)
    (e : S.IsSymmetric) (t0 : 0 ≤ t)
    (support : ∀ v, ‖S v‖ ≤ t*exp (-1)^n*‖M.G v‖)
    (q : L.square x h) (r : (L.addLocal S e).square y k)
    (b : h+(sample s n^2-s^2) • x = u) (c : k+(sample s n^2-s^2) • y = u) :
    sample s n * ‖y-x‖ ≤ 3*(t*exp (-1)^n*‖u‖) := by
  obtain ⟨w,rfl,i,d,f⟩ := test_input M p a q b
  obtain ⟨v,rfl,j⟩ := test r c
  have l : 1 ≤ sample s n := by unfold sample; linarith [Nat.cast_nonneg (α := ℝ) n]
  have g : sample s n ≤ sample s n^2-s^2 := by linarith [high p n,sq_nonneg (n:ℝ)]
  have m : ‖S w‖ ≤ t*exp (-1)^n*‖u‖ / sample s n := by
    rw [le_div_iff₀ (by linarith : 0 < sample s n)]
    have z := mul_le_mul_of_nonneg_left d (show 0 ≤ t*exp (-1)^n by positivity)
    linarith [mul_le_mul_of_nonneg_right (support w) (show 0 ≤ sample s n by linarith)]
  have o : ‖S (L.D w)‖ ≤ 2*(t*exp (-1)^n*‖u‖) := by
    linarith [support (L.D w),mul_le_mul_of_nonneg_left f (show 0 ≤ t*exp (-1)^n by positivity)]
  change L.dom at v
  let z := (L.addLocal S e).D (v-w)
  apply change_price (A := ‖z‖) l g (by positivity)
  dsimp only [z]
  rw [change e w v i j,sub_eq_add_neg (-inner ℝ _ _)]
  apply add_le_add
  · exact ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_left m (norm_nonneg _))
  exact ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_left o (norm_nonneg _))

end ClockFlow.Local.Law
