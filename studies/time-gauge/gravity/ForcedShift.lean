import ForcedBase
import WeightDomain
import AlgebraicForward

/-! # A finite bracket identity for the integrated inverse metric

No inverse-metric multiplier is assumed to preserve the chosen test space.
All three diagonal components are generated from smeared volumes. -/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler HJ HJ.Oscillation Weight Algebraic
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 205000

theorem axis (m : Metric chart) (i : I) (h : R) {f : R}
    (e : ∀ j : I, chart.d j f = if j = i then h else 0) :
    chart.dir (m.metricShift 1 f) f = m.b i i * h^2 := by
  simp only [Electric.Chart.dir,Metric.metricShift,applyVec,Metric.wedge,grad,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Derivation.map_one_eq_zero,mul_zero,
    one_mul,sub_zero,e,mul_ite_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

theorem axis_pair (m : Metric chart) (i : I) :
    chart.dir (m.metricShift 1 (sn i)) (sn i) + chart.dir (m.metricShift 1 (cs i)) (cs i)
      = m.b i i := by
  rw [axis m i (cs i) (fun j => d_sn j i),axis m i (-sn i) (fun j => d_cs j i)]
  have eq {A : Type} [CommRing A] (b s c : A) (h : s^2+c^2=1) :
      b*c^2+b*(-s)^2=b := by linear_combination b*h
  exact eq _ _ _ (circle i)

def shiftedVolume (f : R) := S 1 f (atom (smearedVolume f))

theorem shifted_value (f : R) (z : Q) :
    (shiftedVolume f).val z =
      Complex.I * (avg (chart.dir ((g z).metricShift 1 f) f * (g z).v) : ℂ) := by
  have e := LinearMap.congr_fun (shift_mult (deform 1 f) (smearedVolume f)) seed
  have a : S 1 f seed = 0 := seed_clear 1 _ (fun s hs => by
    rw [mul_one] at hs
    subst s
    intro q
    funext i
    exact zero_mul _)
  rw [br_apply] at e
  change S 1 f (mult (smearedVolume f) seed) - mult (smearedVolume f) (S 1 f seed) = _ at e
  rw [a,map_zero,sub_zero,mult_seed,LinearMap.smul_apply,mult_seed] at e
  rw [shiftedVolume,e,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,atom_apply,
    deform_volume,volume_value,Complex.ofReal_neg,neg_mul_neg]

theorem inverse_pair (i : I) :
    shiftedVolume (sn i) + shiftedVolume (cs i) = Complex.I • atom (diagInv i) := by
  apply Subtype.ext
  funext z
  rw [Submodule.coe_add,Pi.add_apply,shifted_value,shifted_value,← mul_add,← Complex.ofReal_add,
    ← map_add,← add_mul,axis_pair,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,atom_apply]
  change _ = Complex.I * (avg (region.read z (diagInv i)) : ℂ)
  rw [read_diag,mul_comm (g z).v]

#print axioms axis
#print axioms axis_pair
#print axioms shifted_value
#print axioms inverse_pair
end ADM.Quantum.Forced
