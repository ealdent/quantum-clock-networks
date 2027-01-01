import SplitThreeBetaRead
import SplitThreeBetaGrid

/-! # No local vacuum contact at trace degree fourteen -/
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


variable {u : Raw n}

private theorem trace_p (u : Raw n) (s : Cell n) (t : ℝ) (i j : I) :
    read (line u (diagStep n) t) s (p i j) = momentumAt u s i j := by
  simp [read_p,momentumAt,line,diagStep]

theorem one_site_shift (hn : 20 ≤ n) (hu : Supported x u) (t : ℝ) (s : Cell n) :
    read (line u (diagStep n) t) s (betaShift 1 c) = t^15 * principal u s := by
  by_cases hs : s = x
  · subst s
    simp only [betaShift,pairE,read_total,re_mul,re_add,trace_p,movedD_on hn hu,
      moved_on hn hu,diff_on hn hu,mul_zero,zero_add,principal,Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    ring
  have hz (i j : I) : momentumAt u s i j = 0 := by
    rw [momentumAt,hu _ hs,hu _ hs,add_zero,mul_zero]
  simp only [betaShift,pairE,read_total,re_mul,trace_p,principal,hz,zero_mul,
    sum_const_zero,mul_zero]

theorem no_contact (hn : 20 ≤ n) (hu : Supported x u) :
    (jetBlock 14 (grid n (betaShift 1 c))).eval u = 0 := by
  refine next_jet (a:=(count n)⁻¹ * ∑ s, principal u s) ?_
  unfold Next
  simp only [read_grid,one_site_shift hn hu,←Finset.mul_sum]
  convert (Lead.const 0).higher (by decide : 0 < 14) using 1
  funext t
  ring

attribute [local irreducible] SplitADM.betaShift jetBlock grid Block.wick

private theorem vac_eight_away (P : Chart n Slot)
    (hp : ∀ s u, Supported s u → P.eval u = 0) :
    vacuum (Repeat.act (jet n 8 (normal c)) (P.wick (Fock n))) = 0 := by
  have h (s : Cell n) :
      vacuum (Repeat.act (P.wick (Fock n)) (K8 s)) = 0 := by
    rw [act_flip,map_neg,neg_eq_zero,K8]
    exact local_vacuum (flat_local s) (hp s)
  rw [act_flip,jet_eight,smear]
  simp only [map_neg,map_smul,map_sum,h,smul_zero,sum_const_zero,neg_zero]

theorem vac_eight_fourteen (n : ℕ) (hn : 20 ≤ n) :
    vacuum (Repeat.act (jet n 8 (normal c)) (jet n 14 (betaShift 1 c))) = 0 := by
  rw [show jet n 14 (betaShift 1 c) =
    (jetBlock 14 (grid n (betaShift 1 c))).wick (Fock n) from rfl]
  exact vac_eight_away _ (fun _ _ hu => no_contact hn hu)

#print axioms one_site_shift
#print axioms no_contact
#print axioms vac_eight_fourteen
end BetaTest
end ADM.Split.Three
