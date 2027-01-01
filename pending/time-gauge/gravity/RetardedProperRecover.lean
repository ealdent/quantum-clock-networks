import RetardedProperLimit
import RetardedTomography

/-! # The first metric correction distinguishes every spatial metric -/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000


open Filter
open scoped Topology

private theorem polar_energy (z : Q) (a b f k : R) :
    energy z (a*f*nu z) (b*k*nu z) + energy z (b*f*nu z) (a*k*nu z) -
      energy z (a*b*f*nu z) (k*nu z) - energy z (f*nu z) (a*b*k*nu z) =
    2 * f * k * chart.dir ((g z).metricShift 1 a) b := by
  have h := congrArg (region.read z) (pol_B a b f k Half.factor Half.factor)
  simp only [pol,read_sub,map_add,read_energy,map_mul,read_c,map_ofNat] at h
  have he := read_B z a b
  rw [read_energy,read_c,read_c] at he
  rw [nu,h,he]
  change 2 * f * k * nu z * nu z * ((g z).v * _) = _
  calc
    _ = 2 * f * k * chart.dir ((g z).metricShift 1 a) b * ((g z).v * nu z^2) := by ring
    _ = _ := by rw [nu_sq,(g z).volume,mul_one]

theorem polar_correction (z : Q) (a b f k : R) :
    correction z (a*f) (b*k) + correction z (b*f) (a*k) -
      correction z (a*b*f) k - correction z f (a*b*k) =
        2 * avg (f*k*chart.dir ((g z).metricShift 1 a) b) := by
  unfold correction
  have e : 2 * avg (f*k*chart.dir ((g z).metricShift 1 a) b) =
      avg (2 * f * k * chart.dir ((g z).metricShift 1 a) b) := by
    rw [show 2 * f * k * chart.dir ((g z).metricShift 1 a) b =
      2 * (f*k*chart.dir ((g z).metricShift 1 a) b) by ring,two_mul,two_mul,map_add]
  rw [e,← map_add,← map_sub,← map_sub,← polar_energy]
  have e₁ : a*f*(b*k) = a*b*f*k := by ring
  have e₂ : b*f*(a*k) = a*b*f*k := by ring
  have e₃ : f*(a*b*k) = a*b*f*k := by ring
  rw [e₁,e₂,e₃]
  apply congrArg avg
  abel

theorem correction_detects {z y : Q} (h : ∀ f k, correction z f k = correction y f k) :
    (g z).q = (g y).q := by
  have hdir (a b : R) :
      chart.dir ((g z).metricShift 1 a) b = chart.dir ((g y).metricShift 1 a) b := by
    apply detect_field
    intro f
    have he := polar_correction z a b f 1
    simp only [h] at he
    rw [polar_correction,mul_one] at he
    exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he.symm
  have hb : (g z).b = (g y).b := by
    funext i j
    apply eval_ext
    intro x
    obtain ⟨a,ha⟩ := frame x j
    obtain ⟨b,hb⟩ := frame x i
    rw [← entry z x i j a b ha hb,← entry y x i j a b ha hb,hdir]
  calc
    _ = act (g z).q (act (g y).b (g y).q) := by rw [(g y).inverse,act_delta]
    _ = _ := by rw [← hb,← act_assoc,(g z).reverse,delta_act]

#print axioms polar_correction
#print axioms correction_detects
end ADM.Quantum.Retarded
