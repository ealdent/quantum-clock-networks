import LapsePhaseDerivative

/-! # A local window gives inverse-square decay of the mean correlations -/
noncomputable section
namespace ADM.LapseShell.Phase
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Quantum
open scoped Real
set_option maxRecDepth 3400

variable (t : Turn) (i : Fin 3) (e : R)

/-- Two zeros of the window at stationary points allow two integrations
by parts with no division by the angular speed. -/
def window := speed t i ^ 2 * e

def aux (v : R) := 3 * chart.d i v * e^2 + 2 * v * e * chart.d i e

def weight (v : R) := v * aux i e v

theorem differentiate (v : R) :
    chart.d i (v^3 * e^2) = v * weight i e v := by
  simp only [weight,aux,pow_succ,pow_zero,Derivation.map_one_eq_zero,Derivation.leibniz,smul_eq_mul]
  ring

theorem parts (u v : R) : avg (u * chart.d i v) = - avg (chart.d i u * v) := by
  have h := stokes i (u*v)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,mul_comm v] at h
  exact eq_neg_of_add_eq_zero_left h

theorem scale_mean (n m : ℕ) (p : R) :
    ((n:ℝ)-m) * avg p = avg (((n:R)-m) * p) := by
  rw [sub_mul,sub_mul,← nsmul_eq_mul,← nsmul_eq_mul m (avg p),
    ← nsmul_eq_mul n p,← nsmul_eq_mul m p,map_sub,map_nsmul,map_nsmul]

theorem first (n m : ℕ) : ((n:ℝ)-m) * avg ((window t i e)^2 * cosDiff t n m) =
    - avg (weight i e (speed t i) * (speed t i * sinDiff t n m)) := by
  rw [scale_mean]
  let v := speed t i
  have he := parts i (v^3 * e^2) (sinDiff t n m)
  rw [differentiate,(diff_pair t i n m).2] at he

  refine Eq.trans ?_ (he.trans ?_)
  · congr 1
    unfold v window
    ring
  · congr 2
    unfold v
    ring

theorem second (n m : ℕ) :
    ((n:ℝ)-m)^2 * avg ((window t i e)^2 * cosDiff t n m) =
      -avg (chart.d i (weight i e (speed t i)) * cosDiff t n m) := by
  rw [pow_two,mul_assoc,first,mul_neg,scale_mean]
  have h := parts i (weight i e (speed t i)) (cosDiff t n m)
  rw [(diff_pair t i n m).1] at h
  refine Eq.trans ?_ h
  rw [← map_neg]
  congr 1
  ring
#print axioms differentiate
#print axioms parts
#print axioms scale_mean
#print axioms first
#print axioms second

end ADM.LapseShell.Phase
