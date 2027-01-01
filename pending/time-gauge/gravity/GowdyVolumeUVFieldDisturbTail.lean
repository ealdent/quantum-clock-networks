import GowdyVolumeUVFieldDisturbBase

/-! # Geometric decay for a state and test vector with vacuum tails -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Field
open Filter Set
open scoped Topology InnerProductSpace
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
open Product (Op)
open MeasureTheory VolumeUVDirect

variable {x y : State} {M N : ℕ}

theorem norm_point_sq (b : ℝ) : ‖point b‖^2 = 1 / (1 + Real.exp (-b)^2) := by
  rw [point_eq,Complex.sq_norm,Complex.normSq_inv,Complex.normSq_apply]
  simp [Complex.mul_re,Complex.mul_im,sq,-Complex.ofReal_exp]

theorem retain_factor_lt_one (b : ℝ) : (1 + ‖point b‖^2)/2 < 1 := by
  have h : 1 < 1 + Real.exp (-b)^2 := lt_add_of_pos_right _ (by positivity)
  rw [norm_point_sq]
  linarith only [one_div_lt_one_div_of_lt zero_lt_one h]

private theorem port_overlap (hx : Tail N x) (hy : Tail N y) (b : ℝ) :
    ∑ s, ‖⟪y,Binary.port (observable b N) s x⟫_ℂ‖^2 =
      ((1 + ‖point b‖^2)/2) * ‖⟪y,x⟫_ℂ‖^2 := by
  have hp := parallelogram_law_with_norm ℂ ⟪y,x⟫_ℂ (point b * ⟪y,x⟫_ℂ)
  rw [norm_mul (point b)] at hp
  rw [Fintype.sum_bool,Binary.port_true,Binary.port_false,← Complex.coe_smul,
    ← Complex.coe_smul,inner_smul_right,inner_smul_right,inner_add_right,inner_sub_right,
    hx.inner_observable hy b le_rfl,norm_mul,norm_mul,
    Complex.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [hp]

theorem Tail.retain_step (hx : Tail M x) (hy : Tail M y) (b : ℝ) (hN : M ≤ N) :
    retain b (N+1) x y = ((1 + ‖point b‖^2)/2) * retain b N x y := by
  rw [retain,retain,Binary.sum_append,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  have h := port_overlap ((hx.mono hN).branch b le_rfl e) (hy.mono hN) b
  simpa only [instrument,Binary.joint,Binary.branch_append,Binary.branch_port (commute b)] using h

theorem Tail.retain_exact (hx : Tail M x) (hy : Tail M y) (b : ℝ) (n : ℕ) :
    retain b (n+M) x y = ((1 + ‖point b‖^2)/2)^n * retain b M x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add,hx.retain_step hy b (Nat.le_add_left M n),ih,pow_succ' _ n,mul_assoc]

theorem Tail.retain_limit (hx : Tail M x) (hy : Tail M y) (b : ℝ) :
    Tendsto (fun N => retain b N x y) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat M).mp
  simp only [hx.retain_exact hy b]
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (retain_factor_lt_one b)).mul_const
      (retain b M x y)

#print axioms norm_point_sq
#print axioms retain_factor_lt_one
#print axioms Tail.retain_step
#print axioms Tail.retain_exact
#print axioms Tail.retain_limit

end ADM.Gowdy.VolumeUV.Field
