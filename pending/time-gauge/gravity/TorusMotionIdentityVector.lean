import TorusMotionIdentityMean

/-! # Exact divergence source without imposing the zero charge restriction -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Ball Coord frame)
open Real (exp)
variable {s c t : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {z : Q}
  {X A B P : Tensor R}
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 510000

open LatticeLift (flux flux_mean)
open Finset

/-- Contraction with a differentiated metric component. -/
def crossGrad (P X : Tensor R) (a : I) : R :=
  ∑ i, ∑ j, P i j * chart.d i (X a j)

/-- The constant part of the flux is removed only in the first term. -/
def vectorSource (P X : Tensor R) : Vec R := fun a =>
  LatticeExact.center (pair P (dT chart a X)) - (2:ℝ) • crossGrad P X a

private theorem next_flux {q P : Tensor R} (hq : Sym q) (hp : Sym P) (a : I) :
    flux q P a = pair P (dT chart a q) - ((crossGrad P q a + crossGrad P q a) +
      (applyVec q (divT chart P) a + applyVec q (divT chart P) a)) := by
  have h₁ : (∑ i, ∑ j, q a j * chart.d i (P i j)) = applyVec q (divT chart P) a := by
    rw [sum_comm]
    simp only [← Finset.mul_sum,divT,applyVec]
  have h₂ : (∑ i, ∑ j, q i a * chart.d j (P i j)) = applyVec q (divT chart P) a := by
    refine sum_congr rfl fun i _ => ?_
    simp_rw [hp i,hq i a]
    rw [← Finset.mul_sum]
    rfl
  have h₃ : (∑ i, ∑ j, P i j * chart.d j (q i a)) = crossGrad P q a := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [hp i j,hq i a]
  simp only [flux,Derivation.leibniz,smul_eq_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [h₁,h₂,h₃]
  change pair P (dT chart a q) - ((crossGrad P q a + _) + _) = _
  abel

theorem vector_source_eq (hd : Ball s u.t d) (a : I) :
    vectorSource (u.P d) (waveQ d) a =
      applyVec (g (u.core d)).q (divT chart (waveP u d)) a +
      applyVec (g (u.core d)).q (divT chart (waveP u d)) a := by
  have h : LatticeExact.center (flux (g (u.core d)).q (u.P d) a) = 0 :=
    (smul_eq_zero.mp (u.vector hd a)).resolve_left (by norm_num)
  have de (i j l : I) : chart.d i ((g (u.core d)).q j l) = chart.d i ((waveQ d) j l) := by
    rw [split_metric hd,Pi.add_apply,Pi.add_apply,map_add,low_q_const hd,zero_add]
  have dt : dT chart a (g (u.core d)).q = dT chart a (waveQ d) :=
    funext fun j => funext fun l => de a j l
  have cross : crossGrad (u.P d) (g (u.core d)).q a = crossGrad (u.P d) (waveQ d) a := by
    simp only [crossGrad,de]
  have dv : divT chart (waveP u d) = divT chart (u.P d) := by
    funext j
    simp only [divT,waveP,Pi.sub_apply,map_sub,low_p_const hd,sub_zero]
  rw [LatticeExact.center,flux_mean,next_flux (g _).sq (u.sym d),dt,cross] at h
  rw [vectorSource,LatticeExact.center,show (2:ℝ) = 1+1 by norm_num,
    add_smul,one_smul,dv,← sub_eq_zero]
  convert h using 1
  abel

private theorem invert (z : Q) (v : Vec R) :
    applyVec (g z).b (applyVec (g z).q v) = v := by
  funext i
  simp only [applyVec,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul]
  change (∑ j, ADM.act (g z).b (g z).q i j * v j) = _
  simp [(g z).inverse,delta]

theorem divergence_wave (hd : Ball s u.t d) :
    divT chart (waveP u d) =
      (1/2:ℝ) • applyVec (g (u.core d)).b (vectorSource (u.P d) (waveQ d)) := by
  have e : applyVec (g (u.core d)).b (vectorSource (u.P d) (waveQ d)) =
      (2:ℝ) • divT chart (waveP u d) := by
    funext i
    rw [Pi.smul_apply,show (2:ℝ) = 1+1 by norm_num,add_smul,one_smul]
    have e₁ := congrFun (invert (u.core d) (divT chart (waveP u d))) i
    simp only [applyVec,vector_source_eq hd,mul_add,sum_add_distrib] at *
    exact congrArg₂ (· + ·) e₁ e₁
  rw [e,smul_smul,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul]

#print axioms vector_source_eq
#print axioms divergence_wave
end ADM.Quantum.Motion
