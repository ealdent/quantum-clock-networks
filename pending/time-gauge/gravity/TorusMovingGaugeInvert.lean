import TorusMovingGaugeBase

/-! # A finite Neumann construction for the centered anisotropic Laplacian

Approximate the current centered residual by a flat periodic Laplacian,
then use the sharp flat Hessian identity on that single correction.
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

theorem center_avg (a : R) : avg (LatticeExact.center a) = 0 := by
  simp only [LatticeExact.center,map_sub,map_smul,avg_one,smul_eq_mul,mul_one,sub_self]

theorem center_L (a : R) : L (LatticeExact.center a) ≤ L a := by
  apply le_of_sq_le_sq _ (L_nonneg _)
  have hs := TorusStaticKin.residual_identity (0:R) a
  have sn (x : R) : (-x)^2 = x^2 := by ring
  rw [zero_sub,zero_sub,sn,sn,map_neg,map_zero] at hs
  rw [L_sq,L_sq,← pow_two,← pow_two]
  linarith only [hs,sq_nonneg (avg a)]

theorem center_sub (a b : R) :
    LatticeExact.center (a-b) = LatticeExact.center a - LatticeExact.center b := by
  simp only [LatticeExact.center,map_sub,sub_smul]
  abel

theorem center_of_avg {a : R} (h : avg a = 0) : LatticeExact.center a = a := by
  rw [LatticeExact.center,h,zero_smul,sub_zero]

theorem flat_b : (g (flat 0)).b = delta := by
  have e := (g (flat 0)).inverse
  rwa [flat_q,act_delta] at e

theorem flat_const : ∀ i j k, chart.d k ((g (flat 0)).q i j) = 0 := by
  intro i j k
  exact congrFun (congrFun (dT_delta (C:=chart) k) i) j

theorem flat_mean (f : R) : avg (lap delta f) = 0 := by
  rw [← flat_b,gauge_lap_mean flat_const]

private theorem flat_step (a : R) {r : ℝ} (hr : 0 < r) :
    ∃ f : R, avg f = 0 ∧ L (LatticeExact.center a - lap delta f) ≤ r := by
  obtain ⟨b,_,hb⟩ := TorusStaticKin.approximate (flat 0) flat_const
    (LatticeExact.center a) (sq_pos_of_pos hr)
  rw [center_avg,flat_b,zero_pow (by decide : 2 ≠ 0),zero_add] at hb
  refine ⟨LatticeExact.center b,center_avg _,?_⟩
  have e : lap delta (LatticeExact.center b) = lap delta b := by
    simp [LatticeExact.center,lap,hess,jac,grad,pair,Derivation.map_smul]
  apply le_of_sq_le_sq _ hr.le
  rw [e,L_sq,← pow_two]
  exact hb

/-- Perturbation estimate relative to the exact L² flat Hessian isometry. -/
theorem defect (hb : ∀ x, Cap x ((g z).q - delta) (1/256000)) (f : R) :
    L (LatticeExact.center (lap (g z).b f) - lap delta f) ≤
      (9/64000:ℝ) * M (hess f) := by
  have he : LatticeExact.center (lap (g z).b f) - lap delta f =
      LatticeExact.center (pair ((g z).b - delta) (hess f)) := by
    rw [sub_pair,center_sub,← center_of_avg (flat_mean f)]
    rfl
  rw [he]
  exact (center_L _).trans ((gauge_pair_cap (gauge_inverse hb) (hess f)).trans_eq (by ring))

theorem improve (hb : ∀ x, Cap x ((g z).q - delta) (1/256000)) (a : R)
    {r : ℝ} (hr : 0 < r) (ha : L (LatticeExact.center a) ≤ r) :
    ∃ f : R, avg f = 0 ∧ L (LatticeExact.center (a - lap (g z).b f)) ≤ r/2 := by
  obtain ⟨f,hf,h₁⟩ := flat_step a (by positivity : 0 < r/4)
  refine ⟨f,hf,?_⟩
  have h₂ := gauge_L_sub (LatticeExact.center a) (LatticeExact.center a - lap delta f)
  rw [sub_sub_cancel,← gauge_flat_hessian] at h₂
  have h₃ := gauge_L_sub (LatticeExact.center a - lap delta f)
    (LatticeExact.center (lap (g z).b f) - lap delta f)
  rw [sub_sub_sub_cancel_right,← center_sub] at h₃
  linarith only [defect hb f,ha,h₁,h₂,h₃,hr]

theorem finite_inverse (hb : ∀ x, Cap x ((g z).q - delta) (1/256000)) (a : R)
    (n : ℕ) : ∃ f : R, avg f = 0 ∧
      L (LatticeExact.center (a - lap (g z).b f)) ≤ (1/2:ℝ)^n * (1 + L a) := by
  induction n with
  | zero =>
    refine ⟨0,map_zero _,?_⟩
    have hz : lap (g z).b 0 = 0 := by simp [lap,hess,jac,grad,pair]
    rw [hz,sub_zero,pow_zero,one_mul]
    linarith only [center_L a]
  | succ n ih =>
    obtain ⟨f,hf,ha⟩ := ih
    have := L_nonneg a
    obtain ⟨b,hb',he⟩ := improve hb _ (by positivity) ha
    refine ⟨f+b,by rw [map_add,hf,hb',zero_add],?_⟩
    rw [lap_add,← sub_sub,pow_succ]
    exact he.trans_eq (by ring)

theorem choose (hb : ∀ x, Cap x ((g z).q - delta) (1/256000))
    (B : Tensor R) (hη : 0 < η) :
    ∃ f : R, avg f = 0 ∧
      L (LatticeExact.center (pair (g z).q (reduce (g z).b B f))) ≤ η := by
  let a := pair (g z).q B
  have hz : Tendsto (fun n : ℕ => (1/2:ℝ)^n * (1 + L a)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (1 + L a)
  obtain ⟨n,hn⟩ := (hz.eventually (gt_mem_nhds hη)).exists
  obtain ⟨f,hf,he⟩ := finite_inverse hb a n
  exact ⟨f,hf,by rw [reduce_trace]; exact he.trans hn.le⟩

theorem hessian (hb : ∀ x, Cap x ((g z).q - delta) (1/256000))
    (hc : L (LatticeExact.center (pair (g z).q (reduce (g z).b B f))) ≤ η) :
    M (hess f) ≤ 2 * (L (pair (g z).q B) + η) := by
  rw [reduce_trace,center_sub] at hc
  let t := pair (g z).q B
  have h₁ := gauge_L_sub (LatticeExact.center t)
    (LatticeExact.center t - LatticeExact.center (lap (g z).b f))
  rw [sub_sub_cancel] at h₁
  have h₂ := gauge_L_sub (LatticeExact.center (lap (g z).b f))
    (LatticeExact.center (lap (g z).b f) - lap delta f)
  rw [sub_sub_cancel,← gauge_flat_hessian] at h₂
  change M (hess f) ≤ 2 * (L t + η)
  unfold t at *
  linarith only [h₁,h₂,hc,defect hb f,center_L (pair (g z).q B),M_nonneg (hess f)]

#print axioms defect
#print axioms improve
#print axioms finite_inverse
#print axioms choose
#print axioms hessian
end ADM.Quantum.Motion.Moving
