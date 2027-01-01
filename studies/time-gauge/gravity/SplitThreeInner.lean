import SplitThreeReduction
import SplitThree
import SplitThreeCurv

/-! # The inner normal pair in the trace expansion -/
noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
variable {n : ℕ}

/-- The inner pair and actual nested quantum commutator. -/
def innerPair (j : ℕ) : End :=
  Repeat.act (W.action (normal 1) j) (W.action (normal c) j)

def threeNormal (j : ℕ) : End :=
  Repeat.act (W.action (normal c) j) (innerPair j)

theorem nine (j : ℕ) (f : R) : part 9 (W.action (normal f) j) = 0 := by
  rw [part_eq,jet_nine]

theorem pair_sixteen (j : ℕ) : part 16 (innerPair j) = 0 := by
  rw [innerPair,sixteen (nine _ _) (nine _ _),part_eq,part_eq,jet_eight,jet_eight,act_88]

theorem pair_fifteen (j : ℕ) :
    part 15 (innerPair j) =
      (-(lambda (W.index j):ℂ)) •
        Repeat.act (smear (W.index j) 1 K8) (smear (W.index j) c trans) := by
  rw [innerPair,fifteen (nine _ _) (nine _ _)]
  simp only [part_eq,jet_eight,jet_seven,smear_one_U7,smear_cos_U7,add_zero,map_add,map_smul]
  rw [act_87 _ 1 c,add_sub_cancel_left]

def lower (n : ℕ) :=
    Repeat.act (smear n 1 K8) (smear n c H6) -
    Repeat.act (smear n c K8) (smear n 1 H6)

theorem pair_fourteen (j : ℕ) :
    part 14 (innerPair j) = lower (W.index j) +
      (-(lambda (W.index j):ℂ)) •
        Repeat.act (smear (W.index j) 1 K7) (smear (W.index j) c trans) := by
  rw [innerPair,fourteen (nine _ _) (nine _ _)]
  simp only [part_eq,jet_eight,jet_seven,jet_six,smear_one_U7,smear_cos_U7,add_zero,
    map_add,map_smul,act_77,zero_add,lower]

theorem jet_twenty_two (j : ℕ) :
    let n := W.index j
    vacuum (part 22 (threeNormal j)) =
      vacuum (Repeat.act (smear n c K8) (lower n)) -
      (lambda n:ℂ) * (6 * ∑ x : Cell n, ((TorusSpace.eval (node n x) c:ℂ)^2)) := by
  dsimp only
  rw [threeNormal,twenty_two (nine _ _) (pair_sixteen j),pair_fourteen,pair_fifteen,
    part_eq,part_eq,jet_eight,jet_seven,smear_cos_U7,act_add,act_scalar]
  simp only [map_add,map_smul,smul_eq_mul,vac_78t,vac_t8t,vac_87t,map_one,Complex.ofReal_one,
    mul_one,mul_zero,add_zero,neg_mul,sub_eq_add_neg,pow_two]

#print axioms innerPair
#print axioms threeNormal
#print axioms nine
#print axioms pair_sixteen
#print axioms pair_fifteen
#print axioms pair_fourteen
#print axioms jet_twenty_two

end ADM.Split.Three
