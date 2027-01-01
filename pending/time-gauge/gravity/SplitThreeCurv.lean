import SplitThreeCurvMean

/-! # The trace-selected potential as a Wick operator at each cutoff -/
noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000


variable {n : ℕ}

private def weighted (f : R) (P : Cell n → Chart n Slot) : Chart n Slot :=
  (Block.collect univ (fun s => (P s).scale (sample n f s))).scale (count n)⁻¹

private theorem weighted_wick (f : R) (P : Cell n → Chart n Slot) :
    (weighted f P).wick (Fock n) = smear n f (fun s => (P s).wick (Fock n)) := by
  simp only [weighted,Block.wick_scale,Block.wick_collect,smear,Complex.ofReal_inv,sample]

private theorem weighted_eval (f : R) (P : Cell n → Chart n Slot) (x : Raw n) :
    (weighted f P).eval x = mean n (sample n f * fun s => (P s).eval x) := by
  simp only [weighted,Block.eval_scale,Block.eval_collect,mean_eq,Pi.mul_apply]

private def transBlock (s : Cell n) : Chart n Slot :=
  (Block.atom 1 [(s,(1,1),false)]).plus (Block.atom 1 [(s,(2,2),false)])

private theorem trans_eval (s : Cell n) (x : Raw n) : (transBlock s).eval x = transverse x s := by
  simp [transBlock,mono,transverse,fields]

private theorem trans_wick (s : Cell n) : (transBlock s).wick (Fock n) = trans s := by
  simp [transBlock,trans]

private def uBlock (s : Cell n) : Chart n Slot := jetBlock 7 (expand n potential s)

private theorem weighted_u (f : R) (x : Raw n) :
    (weighted f uBlock).eval x = mean n (sample n f * curvature7 x) := by
  simp only [weighted_eval,uBlock,jet_potential_eval]

private theorem weighted_op (n : ℕ) (f : R) :
    (weighted f uBlock).wick (Fock n) = smear n f U7 :=
  weighted_wick _ _

theorem smear_one_U7 (n : ℕ) : smear n 1 U7 = 0 := by
  rw [←weighted_op]
  exact wick_zero _ (fun x => (weighted_u 1 x).trans (curvature_one x))

theorem smear_cos_U7 (n : ℕ) :
    smear n c U7 = (-(lambda n : ℂ)) • smear n c trans := by
  have he : (weighted c transBlock).wick (Fock n) = smear n c trans := by
    rw [weighted_wick]
    simp only [trans_wick]
  rw [←weighted_op,←he,←Complex.ofReal_neg,←Block.wick_scale]
  apply wick_ext
  intro x
  rw [weighted_u,curvature_cos,Block.eval_scale,weighted_eval]
  simp only [trans_eval]

#print axioms smear_one_U7
#print axioms smear_cos_U7
end ADM.Split.Three
