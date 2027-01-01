import LatticeChartInverse

/-! # Joint smoothness of means and boundedness of the mean-free projector -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open LatticeCharge (Site Data charge synth idx)
open scoped ContDiff
variable {f : Family E} {r : ℝ}

def Term.low (a : Term E) : Term E := if a.p = 0 then a else a.scale 0

theorem Term.low_value (a : Term E) (s : E) (x : Point) :
    eval x (a.low.value s) = avg (a.value s) := by
  by_cases h : a.p = 0
  · have e := center_zero a h s
    rw [center,sub_eq_zero] at e
    rw [low,if_pos h]
    conv_lhs => rw [e,map_smul,map_one,smul_eq_mul,mul_one]
  · rw [low,if_neg h,scale_value,zero_smul,map_zero,value,map_smul,mean_sine h,smul_zero]

theorem Term.low_le (a : Term E) : a.low.mass ≤ a.mass := by
  rw [low]
  split
  · exact le_rfl
  · rw [scale_mass,abs_zero,zero_mul]; exact a.nonneg

theorem Cost.mean (hf : Cost f r) : Cost (fun s => avg (f s) • (1:R)) r := by
  obtain ⟨ι,a,hf,hs,hr⟩ := hf
  have hm := Summable.of_nonneg_of_le (fun i => (a i).low.nonneg)
    (fun i => (a i).low_le) hs
  refine ⟨ι,fun i => (a i).low,?_,hm,(hm.tsum_le_tsum (fun i => (a i).low_le) hs).trans hr⟩
  intro s x
  simp only [Term.low_value,map_smul,map_one,smul_eq_mul,mul_one]
  simpa only [one_mul] using sum_mean (a := fun i => (a i).value s) (b := f s)
    (hf s) hs (fun n y => (a n).eval_le s y) 1

theorem Cost.smooth_mean (hf : Cost f r) : ContDiff ℝ ∞ (fun s => avg (f s)) := by
  have e := hf.mean.smooth.comp (contDiff_id.prodMk (contDiff_const (c := (0:Point))))
  simpa only [Function.comp_def,id_eq,map_smul,map_one,smul_eq_mul,mul_one] using e

def Term.high (a : Term E) : Term E := if a.p = 0 then a.scale 0 else a

theorem Term.high_value (a : Term E) (s : E) :
    a.high.value s = center (a.value s) := by
  by_cases h : a.p = 0
  · rw [high,if_pos h,scale_value,zero_smul,center_zero a h]
  · rw [high,if_neg h,center,value,map_smul,mean_sine h,smul_zero,zero_smul,sub_zero]

theorem Term.high_le (a : Term E) : a.high.light ≤ a.light := by
  rw [high]
  split
  · rw [scale_light,abs_zero,zero_mul]; exact a.light_nonneg
  · exact le_rfl

theorem Weak.project (hf : Weak f r) : Weak (fun s => center (f s)) r := by
  obtain ⟨ι,a,hf,hs,hr⟩ := hf
  have hm := Summable.of_nonneg_of_le (fun i => (a i).high.light_nonneg)
    (fun i => (a i).high_le) hs
  refine ⟨ι,fun i => (a i).high,?_,hm,(hm.tsum_le_tsum (fun i => (a i).high_le) hs).trans hr⟩
  intro s x
  simpa only [Term.high_value] using weak_center hf hs s x

#print axioms Cost.smooth_mean
#print axioms Weak.project
end ADM.Quantum.LatticeChart
