import SplitThreeBetaTop

/-! # The degree fifteen translation of the shift is pure longitudinal momentum -/
noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

namespace BetaTest
variable {n : ℕ} {x : Cell n}


theorem read_grid (u : Raw n) (e : E) :
    (grid n e).eval u = (count n)⁻¹ * ∑ s, read u s e := by
  simp only [grid,Block.eval_scale,Block.eval_collect,eval_expand,Repeat.read]

theorem grid_top (u : Raw n) :
    Lead (fun t => (grid n (betaShift 1 c)).eval (line u (diagStep n) t)) 15
      ((count n)⁻¹ * ∑ s, principal u s) := by
  simp only [read_grid]
  exact Lead.scale _ (Lead.sum _ (fun i _ => shift_top u i))

theorem jet_sixteen (n : ℕ) : jet n 16 (betaShift 1 c) = 0 := by
  apply wick_zero
  intro u
  exact jetBlock_eval ((grid_top u).higher (by decide : 15 < 16))

def longitudinal (s : Cell n) : End := (Fock n).φ (s,(0,0),true)

def factor (n : ℕ) := -2 * (Real.sin (mesh n) / mesh n)

theorem jet_fifteen (n : ℕ) :
    jet n 15 (betaShift 1 c) = (factor n:ℂ) • smear n c longitudinal := by
  let B : Chart n Slot := (Block.collect univ (fun s : Cell n =>
    Block.atom (sample n c s) [(s,(0,0),true)])).scale (count n)⁻¹
  have he : B.wick (Fock n) = smear n c longitudinal := by
    simp only [B,Block.wick_scale,Block.wick_collect,Block.wick_atom,Family.W_one,
      Complex.ofReal_inv,sample,smear,longitudinal]
  rw [jet,←he,←Block.wick_scale]
  apply wick_ext
  intro u
  rw [jetBlock_eval (grid_top u)]
  simp only [B,Block.eval_scale,Block.eval_collect,Block.eval_atom,principal_eq,mono,
    List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,factor,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem vac_seven_fifteen (n : ℕ) :
    vacuum (Repeat.act (jet n 7 (normal c)) (jet n 15 (betaShift 1 c))) = 0 := by
  rw [jet_fifteen,map_smul,map_smul,jet_seven,smear_cos_U7,act_flip]
  simp only [map_add,map_smul,map_neg]
  have hm (x : Cell n) :
      vacuum (Repeat.act (smear n c longitudinal) (K7 x)) = 0 := by
    rw [act_flip,map_neg,smear]
    simp only [map_smul,map_sum,longitudinal,vac_7p,smul_zero,sum_const_zero,neg_zero]
  have ht (x : Cell n) :
      vacuum (Repeat.act (smear n c longitudinal) (trans x)) = 0 := by
    rw [act_flip,map_neg,smear]
    simp only [map_smul,map_sum,longitudinal,act_tp,map_zero,smul_zero,sum_const_zero,neg_zero]
  have hz (A : Cell n → End) (h : ∀ x, vacuum (Repeat.act (smear n c longitudinal) (A x)) = 0) :
      vacuum (Repeat.act (smear n c longitudinal) (smear n c A)) = 0 := by
    unfold smear at *
    simp only [map_smul,map_sum,h,smul_zero,sum_const_zero]
  rw [hz K7 hm,hz trans ht,smul_zero,add_zero,neg_zero,smul_zero]

#print axioms read_grid
#print axioms grid_top
#print axioms jet_sixteen
#print axioms longitudinal
#print axioms factor
#print axioms jet_fifteen
#print axioms vac_seven_fifteen
end BetaTest
end ADM.Split.Three
