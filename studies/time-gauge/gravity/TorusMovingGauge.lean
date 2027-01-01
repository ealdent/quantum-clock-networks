import TorusMovingGaugeGradient

/-! # Strong recovery and weak arbitrary-test estimates

Only the weak estimate differentiates the inverse metric.
-/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open scoped Topology
open TorusSpace Wheeler
open LatticeLift (kin kin_add_left kin_add_right kin_scale_right)
open TorusStaticKin (lap hess correction reduce correction_pair kin_swap reduce_trace lap_add)
open TorusLapse (Cap)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000

variable {z : Q} {B A : Tensor R} {f w : R} {η ε : ℝ}

/-- In the flat case the correction has exactly half the squared Hessian norm. -/
theorem flat_part (f : R) :
    M (gaugePart (flat 0) f)^2 = (1/2:ℝ) * L (lap delta f)^2 := by
  have h := gauge_kin_zero flat_const f
  rw [kin,gauge_trace,flat_q,flat_b,delta_both,half,← Algebra.smul_def,
    map_sub,map_smul,smul_eq_mul,← M_sq,← L_sq] at h
  exact sub_eq_zero.mp h

theorem part_le (hb : ∀ x, Cap x ((g z).q - delta) (1/256000)) (f : R) :
    M (gaugePart z f) ≤ 2 * L (lap (g z).b f) := by
  have h₀ : M (gaugePart (flat 0) f) ≤ M (hess f) := by
    apply le_of_sq_le_sq _ (M_nonneg _)
    rw [flat_part,gauge_flat_hessian]
    linarith only [sq_nonneg (L (lap delta f))]
  have hflat : ∀ x, Cap x ((g (flat 0)).q - delta) (1/256000) := by
    intro x i j
    rw [flat_q,sub_self]
    simp only [Pi.zero_apply,map_zero,abs_zero]
    norm_num
  have hd : ∀ x, Cap x ((g z).b - (g (flat 0)).b) (1/64000) := by
    rw [flat_b]
    exact gauge_inverse hb
  have h₁ := gauge_change hflat hb hd f
  have h₂ := M_add (gaugePart z f - gaugePart (flat 0) f) (gaugePart (flat 0) f)
  rw [sub_add_cancel] at h₂
  have h₃ := gauge_pair_cap (gauge_inverse hb) (hess f)
  have h₄ := gauge_L_sub (lap (g z).b f) (pair ((g z).b - delta) (hess f))
  rw [show lap (g z).b f - pair ((g z).b - delta) (hess f) = lap delta f from
    by rw [lap,sub_pair,sub_sub_cancel]; rfl,← gauge_flat_hessian] at h₄
  linarith only [h₀,h₁,h₂,h₃,h₄,M_nonneg (hess f)]

theorem recover (hb : ∀ x, Cap x ((g z).q - delta) (1/256000)) (B : Tensor R) (f : R) :
    M B ≤ 37 * M (reduce (g z).b B f) + 2 * L (pair (g z).q B) := by
  let U := reduce (g z).b B f
  have ht : lap (g z).b f = pair (g z).q B - pair (g z).q U := by
    unfold U
    rw [reduce_trace,sub_sub_cancel]
  have hd := part_le hb f
  rw [ht] at hd
  have h := M_add U (gaugePart z f)
  rw [gauge_split z B f] at h
  have hq : ∀ x, Cap x (g z).q 2 := gauge_entry (m:=1/256000) (by norm_num) hb
  change M B ≤ 37 * M U + 2 * L (pair (g z).q B)
  linarith only [h,hd,gauge_L_sub (pair (g z).q B) (pair (g z).q U),gauge_pair_cap hq U]

theorem cross_act (S T F : Tensor R) :
    gaugeCross S T F = pair F S • T - act S (act F (transpose T)) := by
  funext i j
  simp only [gaugeCross,act,transpose,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have he (k : I) : (∑ l, T j l * F k l) = ∑ l, F k l * T j l :=
    Finset.sum_congr rfl fun l _ => mul_comm _ _
  simp only [he]

theorem adj_derivative (A F : Tensor R) (k : I) :
    dT chart k (gaugeAdj A F) = gaugeCross A A (dT chart k F) +
      gaugeCross (dT chart k A) A F + gaugeCross A (dT chart k A) F := by
  rw [gaugeAdj,both_act,dT_sub,dT_scale,dT_pair,dT_act,dT_act,dT_transpose,
    act_add,add_smul,cross_act,cross_act,cross_act]
  abel

theorem adj_div (hb : ∀ x, Cap x ((g z).q - delta) (1/256000))
    (hd : ∀ x k, Cap x (dT chart k (g z).b) ε) (he : ε ≤ 1/64000) (F : Tensor R) :
    W (divT chart (gaugeAdj (g z).b F)) ≤ 648 * H1 F := by
  have hi := gauge_entry (m:=1/64000) (by norm_num) (gauge_inverse hb)
  rw [show 648 * H1 F = 3*(3*(72*H1 F)) by ring]
  refine gauge_W_entries fun i => gauge_L_sum fun k => ?_
  have hd' : ∀ x, Cap x (dT chart k (g z).b) 1 :=
    fun x => (hd x k).le (le_trans he (by norm_num))
  change L (dT chart k (gaugeAdj (g z).b F) k i) ≤ _
  rw [adj_derivative,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,H1]
  refine (L_add _ _).trans ((add_le_add (L_add _ _) le_rfl).trans ?_)
  linarith only [gaugeCross_entry hi hi (dT chart k F) k i,gaugeCross_entry hd' hi F k i,
    gaugeCross_entry hi hd' F k i,M_d F k]

theorem weak (hb : ∀ x, Cap x ((g z).q - delta) (1/256000))
    (hd : ∀ x k, Cap x (dT chart k (g z).b) ε) (he : ε ≤ 1/64000)
    (B F : Tensor R) (f : R) :
    |avg (pair F B)| ≤ 324 * H1 F * (M (reduce (g z).b B f) + W (grad chart f)) := by
  let U := reduce (g z).b B f
  have h₁ : |avg (pair F (gaugePart z f))| ≤ 324 * H1 F * W (grad chart f) := by
    rw [gauge_test_eq,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    have h := (W_cs (divT chart (gaugeAdj (g z).b F)) (grad chart f)).trans
      (mul_le_mul_of_nonneg_right (adj_div hb hd he F) (W_nonneg _))
    linarith only [h]
  calc
    _ = |avg (pair F U) + avg (pair F (gaugePart z f))| := by
      rw [← map_add,← pair_add,gauge_split]
    _ ≤ M F * M U + 324 * H1 F * W (grad chart f) :=
      (abs_add_le _ _).trans (add_le_add (M_cs F U) h₁)
    _ ≤ _ := by
      change _ ≤ 324 * H1 F * (M U + W (grad chart f))
      unfold H1
      linarith only [mul_nonneg (M_nonneg F) (M_nonneg U),mul_nonneg (G_nonneg F) (M_nonneg U)]

#print axioms flat_part
#print axioms part_le
#print axioms recover
#print axioms adj_derivative
#print axioms adj_div
#print axioms weak
end ADM.Quantum.Motion.Moving
