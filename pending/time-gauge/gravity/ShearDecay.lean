import HJWeakModes
import HJTensorNorm

/-! # Fourier coefficients of every smooth metric probe decay faster than any fixed power -/
noncomputable section
namespace ADM.Quantum.Shear
open TorusSpace Wheeler HJ Filter MeasureTheory
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1100000

def coef (a : R) (n : ℕ) : ℝ := 2 * avg (mode n * a)

def negLap (a : R) : R := -(∑ i, chart.d i (chart.d i a))

theorem lap_coef (a : R) (n : ℕ) : coef (negLap a) n = (n:ℝ)^2 * coef a n := by
  have h : avg (mode n * negLap a) = avg (dot (grad chart a) (grad chart (mode n))) := by
    simp only [negLap,Finset.mul_sum,map_sum,← Finset.sum_neg_distrib,dot]
    apply Finset.sum_congr rfl
    intro i _
    have e := stokes i (mode n * chart.d i a)
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add] at e
    erw [_root_.mul_neg,map_neg]
    unfold grad
    linarith
  rw [coef,coef,h,mode_energy]
  ring

theorem rapid (a : R) (j : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2*j) * coef a n) atTop (𝓝 0) := by
  induction j generalizing a with
  | zero =>
    simpa [coef, mul_comm a] using (Oscillation.weak_mode a).const_mul 2
  | succ j ih =>
    convert ih (negLap a) using 1
    funext n
    rw [lap_coef,Nat.mul_succ,pow_add,mul_assoc]

#print axioms lap_coef
#print axioms rapid
end ADM.Quantum.Shear
