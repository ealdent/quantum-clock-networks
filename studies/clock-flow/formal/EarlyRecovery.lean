import ClockFlow.CancelGround

/-! Subsequence optimality at infinity fixes every earlier cut that
is separated from the same far ports. No optimality at the earlier
cut and no choice of a path in the graph are assumed. -/
noncomputable section
namespace ClockFlow.Backward.Reading
open Module Filter Topology Sustained Distance
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {q : ℝ} {S : Signal Y q} {R : Reading S} {f : ℕ → ℕ}

theorem early_zero (u : Tendsto f atTop atTop) (h : R.optimal f)
    {k : ℕ} {x : Y} (A : R.Early k x) : inner ℝ x (S.D k) = 0 := by
  let l := fun n => f n-k
  have a : Tendsto l atTop atTop := by
    rw [tendsto_atTop]
    intro n
    filter_upwards [u.eventually (eventually_ge_atTop (n+k))] with j hj
    show n ≤ f j-k
    omega
  have r : Tendsto (fun j => ‖S.D (k+l j)-R.B (k+l j) (S.D (k+l j))‖) atTop (𝓝 0) := by
    apply (R.recover u h).congr'
    filter_upwards [u.eventually (eventually_ge_atTop k)] with j hj
    rw [show k+l j = f j from Nat.add_sub_of_le hj]
  have d : Tendsto (fun j => inner ℝ (op S.T (l j) x) (S.D (k+l j))) atTop (𝓝 0) := by
    apply squeeze_zero_norm
    · exact fun j => (Real.norm_eq_abs _).trans_le (A.estimate (l j))
    simpa using r.const_mul (‖x-A.g‖+‖A.b‖)
  have b := tendsto_atTop_mono (g := fun j => k+2*l j) (fun n => by dsimp only; omega) a
  have y := (S.decay x).comp b
  have w := (d.const_mul 2).sub y
  simp only [Function.comp_apply,S.nonzero_mean _ k (rfl : inner ℝ x (S.D k) = _),
    add_sub_cancel_right,mul_zero,sub_zero] at w
  exact tendsto_nhds_unique tendsto_const_nhds w

theorem recover_cut (u : Tendsto f atTop atTop) (h : R.optimal f)
    (k : ℕ) (U : End ℝ Y) (p : detector U)
    (a : R.Early k (U (S.D k))) :
    U (S.D k) = 0 := by
  have d := early_zero u h a
  rw [real_inner_comm,p] at d
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp d)

theorem recover_vector (u : Tendsto f atTop atTop) (h : R.optimal f)
    (k : ℕ) (U : End ℝ Y) (p : detector U)
    (a : R.Early k (U (S.D k)))
    (start : U (op S.T k (R.w+S.e)) = op S.T k (R.w+S.e)) :
    U (wave k (pole q) • R.w + q^k • S.v) = op S.T k (R.w+S.e) := by
  have e := recover_cut u h k U p a
  have c : wave k (pole q) • R.w + q^k • S.v = op S.T k (R.w+S.e)+S.D k := by
    rw [Signal.D,map_add,eigen _ R.base]
    abel
  rw [c,map_add,e,start,add_zero]

end ClockFlow.Backward.Reading
