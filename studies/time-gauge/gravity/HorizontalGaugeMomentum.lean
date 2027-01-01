import HorizontalGaugeVariation

/-! # Canonical momentum versus the angular covariance of a moving metric

At a point let C=RᵀπR in the initial frame q=RRᵀ and λ=N/v.
Y is the leading matrix of log v and F is that of log q(a,a)
for a fixed nonzero direction. The metric law prescribes three
Gram products, up to a single unknown common factor. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open Angular Matrix
namespace Canonical

/-- Rank-one orthogonal projection, allowing any direction. -/
structure Direction (P : Table) : Prop where
  symmetric : Pᵀ = P
  one : P.trace = 1
  square : P*P = P

def dy (l : ℝ) (C : Table) : Table :=
  (l/4) • (C.trace • (1:Table) - (2:ℝ) • C)

def df (l : ℝ) (C P : Table) : Table :=
  l • ((2:ℝ) • (C*P + P*C) - (2*(C*P).trace) • P - C -
       ((C*P).trace - C.trace/2) • (1:Table))

def Pairing (Y F : ℝ → Table) (t : ℝ) := (Y t * F t).trace

def Rate (Y : ℝ → Table) (A : Table) :=
  ∀ i j : Axis, HasDerivAt (fun t => Y t i j) (A i j) 0

theorem Rate.pair {Y F : ℝ → Table} {A B : Table}
    (hy : Rate Y A) (hf : Rate F B) :
    HasDerivAt (Pairing Y F) ((A * F 0).trace + (Y 0 * B).trace) 0 := by
  have hd := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) fun j _ => (hy i j).mul (hf j i)
  simpa only [Pairing,Matrix.trace,diag_apply,Matrix.mul_apply,Finset.sum_add_distrib]
    using hd

theorem trace_dy (l : ℝ) (C : Table) : (dy l C).trace = l*C.trace/4 := by
  norm_num [dy,trace_sub,trace_smul,smul_eq_mul,Axis]
  ring

variable {P C : Table} {Y F : ℝ → Table} {l : ℝ}

theorem Direction.trace_df (h : Direction P) (l : ℝ) (C : Table) :
    (df l C P).trace = l*(C.trace/2 - (C*P).trace) := by
  simp only [df,trace_smul,trace_add,trace_sub,trace_one,smul_eq_mul,h.one,
    trace_mul_comm P C]
  rw [show (Fintype.card Axis : ℝ) = 3 by norm_num [Axis]]
  ring

theorem Direction.dy_p (h : Direction P) (l : ℝ) (C : Table) :
    (dy l C * P).trace = l/4*(C.trace - 2*(C*P).trace) := by
  simp only [dy,smul_mul_assoc,sub_mul,one_mul,trace_sub,trace_smul,h.one,
    smul_eq_mul,mul_one]

theorem Direction.df_p (h : Direction P) (l : ℝ) (C : Table) :
    (df l C P * P).trace = l*C.trace/2 := by
  have e : (P*C*P).trace = (C*P).trace := by
    rw [trace_mul_cycle,h.square,trace_mul_comm]
  simp only [df,smul_mul_assoc,sub_mul,add_mul,one_mul,trace_sub,trace_smul,trace_add,
    e,mul_assoc C P P,h.square,h.one,smul_eq_mul]
  ring

theorem volume (hy : Rate Y (dy l C)) (hy0 : Y 0 = 1) :
    HasDerivAt (Pairing Y Y) (l*C.trace/2) 0 := by
  have hh := hy.pair hy
  rw [hy0,mul_one,one_mul,trace_dy] at hh
  convert hh using 1
  ring

theorem direction (h : Direction P) (hf : Rate F (df l C P))
    (hf0 : F 0 = (2:ℝ) • P) :
    HasDerivAt (Pairing F F) (2*l*C.trace) 0 := by
  have hh := hf.pair hf
  rw [hf0,trace_mul_comm ((2:ℝ) • P),mul_smul_comm,trace_smul,h.df_p,smul_eq_mul] at hh
  convert hh using 1
  ring

theorem mixed (h : Direction P) (hy : Rate Y (dy l C)) (hy0 : Y 0 = 1)
    (hf : Rate F (df l C P)) (hf0 : F 0 = (2:ℝ) • P) :
    HasDerivAt (Pairing Y F) (l*(C.trace - 2*(C*P).trace)) 0 := by
  have hh := hy.pair hf
  rw [hf0,hy0,one_mul,mul_smul_comm,trace_smul,h.dy_p,h.trace_df,smul_eq_mul] at hh
  convert hh using 1
  ring

theorem density (r : ℕ) (L : ℝ) (hy : Rate Y (dy l C)) (hy0 : Y 0 = 1) :
    HasDerivAt (fun t => L * Real.exp (3/Tail.degree r * Real.log (Pairing Y Y t/3)))
      (L * l * C.trace / (2*Tail.degree r)) 0 := by
  have h0 : Pairing Y Y 0 / 3 = 1 := by norm_num [Pairing,hy0,Axis]
  have ht := ((((volume hy hy0).div_const 3).log (by rw [h0]; exact one_ne_zero)).const_mul
    (3/Tail.degree r)).exp.const_mul L
  convert ht using 1
  rw [h0,Real.log_one,mul_zero,Real.exp_zero]
  ring

#print axioms volume
#print axioms direction
#print axioms mixed
#print axioms density
end Canonical
end ADM.MovingGauge.Horizontal
