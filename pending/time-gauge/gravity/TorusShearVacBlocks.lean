import TorusShearVacHom

/-! # The kinetic polynomial and the exact trace relation in the diagonal chart -/
noncomputable section
namespace ADM.Quantum.TorusShearVac
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open TorusQuantum (Width Mode Occ)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {S : Finset Site} {c s r x y : ℝ}

open LatticeLift (pair_rate kin kin_scale_left kin_scale_right)

def G (x y t : ℝ) := 3*t + 2*x*y
def K (x y t : ℝ) := (2*x^2 - 3/2)*t^2 + 2*x*y*t + 2*y^2

@[local simp] private theorem entry_last {α : Type} (a : α) (b : Fin 2 → α) :
    Matrix.vecCons a b (2:I) = b 1 := rfl

theorem det_blocks (x : ℝ) : eval 0 (det (blocks 1 x)) = 1-x^2 := by
  simp only [det,map_mul,map_add,map_sub,blocks_eval]
  norm_num [entries]
  ring

theorem pair_blocks (x y t : ℝ) : eval 0 (pair (blocks 1 x) (blocks t y)) = G x y t := by
  simp only [pair,map_sum,map_mul,blocks_eval]
  norm_num [entries,Fin.sum_univ_three,G]
  ring

theorem kin_blocks (x y t : ℝ) :
    eval 0 (kin (blocks 1 x) (blocks t y) (blocks t y)) = K x y t := by
  rw [kin,map_sub,map_mul,map_mul,pair_blocks,show eval 0 (half R) = 1/2 from rfl]
  simp only [pair,both,map_sum,map_mul,blocks_eval]
  norm_num [entries,Fin.sum_univ_three,G,K]
  ring

variable (u : TorusModuli.Chart S s c) (h : Inside s u.t (line S r x y))

def tracePart (r x y : ℝ) : ℝ := Real.exp (2*r) * (avg (diag (u.Z (line S r x y))) / 3)

theorem chart_H (r x y : ℝ) :
    u.H (line S r x y) = c/2 * G x y (tracePart u r x y) := by
  simp only [TorusModuli.Chart.H,line,line_pair,G,tracePart]
  ring

include h in
theorem scaled_P :
    Real.exp (2*r) • u.P (line S r x y) = blocks (tracePart u r x y) y := by
  obtain ⟨t,ht⟩ := line_isotropic u h
  have e : avg (diag (u.Z (line S r x y))) = t*3 := by
    rw [ht,← pair_delta,pair_rate,LatticeChart.delta_trace,map_smul,smul_eq_mul]
    have e : avg (3:R) = 3 := by
      rw [show (3:R) = 1+1+1 by ring,map_add,map_add,avg_one]; norm_num
    rw [e]
  rw [TorusModuli.Chart.P,smul_add,smul_smul,ht,tracePart,e,blocks,smul_smul]
  change (Real.exp (2*r)*Real.exp (-(2*r))) • TorusModuli.field ((shear y,0) : TorusModuli.Coord S) +
    (Real.exp (2*r)*t) • (delta : Tensor R) = _
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul,line_field,
    mul_div_cancel_right₀ t (by norm_num : (3:ℝ) ≠ 0),add_comm]

#print axioms kin_blocks
#print axioms chart_H
#print axioms scaled_P

end ADM.Quantum.TorusShearVac
