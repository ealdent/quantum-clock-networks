import HorizontalGaugeMismatch

/-! # Differentiating the actual canonical rates along metric perturbations

Use the initial orthonormal frame. Along Q=I+2sX, the lapse-density
coefficient is l/√det Q, the trace is tr(QC), and the directional
Rayleigh quotient is tr(QCQ P)/tr(QP). -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open Angular Matrix
namespace Canonical

def ray (X : Table) (s : ℝ) : Table := 1 + (2*s) • X

@[simp] theorem ray_zero (X : Table) : ray X 0 = 1 := by simp [ray]

variable (X C P : Table) (l : ℝ)
theorem ray_rate (i j : Axis) :
    HasDerivAt (fun s => ray X s i j) (2*X i j) 0 := by
  simpa only [ray,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_one] using
    ((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const (X i j)).const_add ((1:Table) i j))

theorem det_rate : HasDerivAt (fun s => (ray X s).det) (2*X.trace) 0 := by
  let h := ray_rate X
  have a (i j k : Axis) := ((h 0 i).mul (h 1 j)).mul (h 2 k)
  have z := ((((a 0 1 2).sub (a 0 2 1)).sub (a 1 0 2)).add (a 1 2 0)).add (a 2 0 1)
  have g := z.sub (a 2 1 0)
  simp only [det_fin_three]
  convert g using 1
  simp [Matrix.trace,Axis,Fin.sum_univ_three ]
  ring

def lambda (l : ℝ) (X : Table) (s : ℝ) := l / Real.sqrt (ray X s).det
def tr (C X : Table) (s : ℝ) := (ray X s * C).trace
def p (C P X : Table) (s : ℝ) :=
  (ray X s * C * ray X s * P).trace / (ray X s * P).trace

theorem lambda_rate : HasDerivAt (lambda l X) (-l*X.trace) 0 := by
  have h := (det_rate X).sqrt (by simp)
  have g := (hasDerivAt_const (0:ℝ) l).div h (by simp)
  convert g using 1
  simp

theorem tr_rate : HasDerivAt (tr C X) (2*(C*X).trace) 0 := by
  have h := (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const ((X*C).trace)).const_add C.trace
  unfold tr
  simpa only [ray,add_mul,one_mul,smul_mul_assoc,trace_add,trace_smul,
    smul_eq_mul,trace_mul_comm X C,mul_one] using h

theorem num_rate : HasDerivAt (fun s => (ray X s * C * ray X s * P).trace)
    (2*((C*P+P*C)*X).trace) 0 := by
  have hR : Rate (ray X) ((2:ℝ) • X) := ray_rate X
  have h (Q : Table) : Rate (fun s => ray X s * Q) ((2:ℝ) • X * Q) := by
    intro i j
    exact HasDerivAt.fun_sum (u:=Finset.univ) fun k _ => (hR i k).mul_const (Q k j)
  have hh := (h C).pair (h P)
  simp only [ray_zero,one_mul,smul_mul_assoc,mul_smul_comm,trace_smul,smul_eq_mul] at hh
  unfold Pairing at hh
  simp only [← mul_assoc] at hh
  convert hh using 1
  rw [add_mul,trace_add,trace_mul_cycle C P X,trace_mul_cycle C X P]
  ring

theorem p_rate (hp : Direction P) : HasDerivAt (p C P X)
    (2*((C*P+P*C)*X).trace - 2*(C*P).trace*(P*X).trace) 0 := by
  have h := (num_rate X C P).div (tr_rate X P) (by simp [tr,hp.one])
  convert h using 1
  simp only [tr,ray_zero,one_mul,mul_one,hp.one]
  ring

#print axioms det_rate
#print axioms lambda_rate
#print axioms p_rate
end Canonical
end ADM.MovingGauge.Horizontal
