import GowdyBeamPrimitive

/-! # Direct equality to the gravitational observable on exact vacuum metrics -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Defect (Pair low high phi gamma effective J)
variable {A k t a b h : ℝ}

def change (G : Field) (a b : ℝ) :=
  (total G b 0 - total G a 0) / circumference

theorem portion_integrable (f : Pair k) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t => f.level t/t) volume a b := by
  apply on_positive _ ha hb
  intro t ht
  have hc := (f.c.dp ht).continuousAt
  have hs := (f.s.dp ht).continuousAt
  have gc := (f.c.dq ht).continuousAt
  have gs := (f.s.dq ht).continuousAt
  unfold Pair.level
  exact (((hc.pow 2).add (hs.pow 2)).add
    ((continuousAt_const.mul (continuousAt_id.pow 2)).mul ((gc.pow 2).add (gs.pow 2)))).div_const 4
    |>.div continuousAt_id ht.ne'

theorem change_formula {F : Field} {u v : ℝ → ℝ} (hf : Smooth2 F)
    (ha : 0 < a) (hb : 0 < b) (hu : IntervalIntegrable u volume a b)
    (hv : IntervalIntegrable v volume a b)
    (he : ∀ t : ℝ, 0 < t → total (dt F) t 0 = circumference * (u t + v t)) :
    change F a b = (∫ t in a..b, u t) + ∫ t in a..b, v t := by
  rw [change,div_eq_iff circumference_pos.ne',total_difference (Defect.first hf) ha hb,
    ← intervalIntegral.integral_add hu hv,mul_comm _ circumference,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun t ht => he t (time_pos ha hb ht))

theorem vacuum_change (A : ℝ) (n : ℕ) (ha : 0 < a) (hb : 0 < b) :
    change (gamma A n) a b = portion (low A) a b + portion (high A n) a b := by
  refine change_formula (Defect.smooth_gamma A n) ha hb
    (portion_integrable _ ha hb) (portion_integrable _ ha hb) ?_
  intro t ht
  rw [← two_energy A n ht]
  exact intervalIntegral.integral_congr (fun x _ => (Defect.reduced A n (t,x) ht).2.1)

theorem ideal_vacuum (A : ℝ) (hh : 0 < h) (ha : 0 < a) (hb : 0 < b) :
    ideal (accumulated zero_lt_one ha hb) A h = change (gamma A (idx h)) a b := by
  rw [ideal_eq A hh, vacuum_change A _ ha hb]

theorem effective_change (A : ℝ) (ha : 0 < a) (hb : 0 < b) :
    change (effective A) a b = portion (low A) a b + (b-a) * J A := by
  have hJ : (∫ _ in a..b, J A) = (b-a)*J A := by simp [intervalIntegral.integral_const]
  rw [← hJ]
  refine change_formula (Defect.effective_smooth A) ha hb
    (portion_integrable _ ha hb) (intervalIntegrable_const) ?_
  intro t ht
  have he := Defect.energy_cont (low A).regular ht
  rw [mul_add,← one_energy A ht]
  unfold total
  have h : (∫ _ in (0:ℝ)..0+2*Real.pi, J A) = circumference * J A := by
    simp [intervalIntegral.integral_const,circumference]
  rw [← h,← intervalIntegral.integral_add (he.intervalIntegrable _ _) intervalIntegrable_const]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [Defect.effective_t A (t,x) ht,((low A).solves (t,x) ht).2.1]

theorem total_limit (A : ℝ) (ht : 0 < t) :
    Tendsto (fun n => total (gamma A n) t 0) atTop (𝓝 (total (effective A) t 0)) := by
  have hm : Defect.Weak (gamma A) (effective A) := Defect.Weak.strong
    (fun n => (Defect.first (Defect.smooth_gamma A n)).cont)
    (Defect.first (Defect.effective_smooth A)).cont (fun _ => Defect.gamma_limit A)
  have h := hm.slice (w:=1) (fun _ _ => contDiffAt_const) 0 (0+2*Real.pi) ht
  simpa only [total,Pi.one_apply,one_mul] using h

theorem ideal_limit (A : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (ideal (accumulated zero_lt_one ha hb) A) small (𝓝 (change (effective A) a b)) := by
  refine ((((total_limit A hb).sub (total_limit A ha)).div_const circumference).comp
    idx_limit).congr' ?_
  filter_upwards [h_pos] with h hh
  exact (ideal_vacuum A hh ha hb).symm

#print axioms ideal_vacuum
#print axioms effective_change
#print axioms ideal_limit


theorem low_change (A : ℝ) (ha : 0 < a) (hb : 0 < b) :
    change (low A).G a b = portion (low A) a b := by
  have e := change_formula (low A).smooth_G ha hb
    (portion_integrable (low A) ha hb) (v:=fun _ => 0) intervalIntegrable_const
  have h := e (by
    intro t ht
    rw [add_zero,← one_energy A ht]
    exact intervalIntegral.integral_congr (fun x _ => ((low A).solves (t,x) ht).2.1))
  simpa only [intervalIntegral.integral_zero,add_zero] using h

theorem excess (A : ℝ) (ha : 0 < a) (hb : 0 < b) :
    change (effective A) a b - change (low A).G a b = (b-a)*J A := by
  rw [effective_change A ha hb,low_change A ha hb,add_sub_cancel_left]

#print axioms excess

end ADM.Gowdy.Beam
