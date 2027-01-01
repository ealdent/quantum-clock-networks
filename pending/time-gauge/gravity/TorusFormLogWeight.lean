import TorusFormPower

/-! # Failure at the logarithmically strengthened squared energy weight -/
noncomputable section
namespace ADM.Quantum.TorusForm
open Filter Set
open LatticeCharge (Site)
open TorusQuantum
open ScaleTT (waveSites waveSites_freq waveSites_disjoint widthConstant widthConstant_pos)
open scoped Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 990000

variable {S T : Finset Site} {N L n m : ℕ} {c : ℝ}

def logWeight (i : Block S L) : ℝ := (energy i.val)^2 * (1 + Real.log (energy i.val))

def logEnvelope (n : ℕ) : ℝ := (linear n)^2 * (1 + Real.log (linear n))

theorem logWeight_pos (i : Block S L) : 0 < logWeight i := by
  have hx := energy_ge i.val
  have hp := Real.log_nonneg hx
  have h := zero_lt_one.trans_le hx
  unfold logWeight
  positivity

@[simp] theorem logWeight_vac : logWeight (vac S L) = 1 := by
  simp [logWeight,vac]

theorem log_bound : Dominated logEnvelope (logWeight (S:=S) (L:=L)) := by
  intro n i hi
  have he := hi.energy_le
  have hp := zero_lt_one.trans_le (energy_ge i.val)
  exact mul_le_mul (pow_le_pow_left₀ hp.le he 2)
    (add_le_add_left (Real.log_le_log hp he) _)
    (add_nonneg zero_le_one (Real.log_nonneg (energy_ge _))) (sq_nonneg _)

private def a (n : ℕ) := 1 + Real.log (linear n)
private theorem a_pos (n : ℕ) : 0 < a n := by
  have hh : 1 ≤ linear n := by unfold linear; linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg hh)

private theorem log_step (n : ℕ) :
    (Real.log (a (n+1)) - Real.log (a n)) / 256 ≤ ((n:ℝ)+1) / logEnvelope n := by
  have hm := a_pos n
  have hn := a_pos (n+1)
  have hy : 0 < linear n := by unfold linear; positivity
  have hv : 0 < linear (n+1) := by unfold linear; positivity
  have hx : 0 < (n:ℝ)+1 := by positivity
  have hd : a (n+1) - a n ≤ 1 / ((n:ℝ)+1) := by
    rw [a,a,add_sub_add_left_eq_sub,← Real.log_div hv.ne' hy.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hv hy)).trans_eq ?_
    unfold linear
    push_cast
    field_simp
    ring
  rw [← Real.log_div hn.ne' hm.ne']
  calc
    _ ≤ (a (n+1) / a n - 1) / 256 :=
      div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hn hm)) (by norm_num)
    _ = ((a (n+1) - a n) / a n) / 256 := by rw [sub_div (a (n+1)) (a n),div_self hm.ne']
    _ ≤ (1 / ((n:ℝ)+1) / a n) / 256 :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hd hm.le) (by norm_num)
    _ = _ := by
      change _ = _ / ((16 * ((n:ℝ)+1))^2 * a n)
      field_simp
      ring

theorem log_cost (N : ℕ) :
    (Real.log (1 + Real.log (linear N)) - Real.log (1 + Real.log (linear 0))) / 256 ≤
      testCost logEnvelope N := by
  rw [← Finset.sum_range_sub (fun n => Real.log (1 + Real.log (linear n))),Finset.sum_div]
  exact Finset.sum_le_sum fun n _ => log_step n

theorem log_diverges : Tendsto (testCost logEnvelope) atTop atTop := by
  have he : Tendsto linear atTop atTop := by
    refine tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    unfold linear
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have ha : Tendsto a atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
      (Real.tendsto_log_atTop.comp he)
  have hb := Real.tendsto_log_atTop.comp ha
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [hb.eventually (eventually_ge_atTop (256 * B + Real.log (a 0)))] with N hN
  apply le_trans _ (log_cost N)
  change 256 * B + Real.log (a 0) ≤ Real.log (a N) at hN
  change B ≤ (Real.log (a N) - Real.log (a 0)) / 256
  linarith

#print axioms log_bound
#print axioms log_cost
#print axioms log_diverges

end ADM.Quantum.TorusForm
