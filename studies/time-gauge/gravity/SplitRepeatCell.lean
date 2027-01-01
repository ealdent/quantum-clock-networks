import SplitRepeatCurvature
import SplitRepeatTrace

/-! # The local quadratic momentum observable and its operator adjoint action -/
noncomputable section
namespace ADM.Split.Repeat
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {ι α κ A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}

theorem act_two (Z : A) (F : Family ι A) (l m : List ι) (h : l.length ≤ 1)
    (k : m.length ≤ 1) : act Z (F.W (l++m)) = act Z (F.W l * F.W m) := by
  cases l with
  | nil => simp
  | cons a l =>
    cases m with
    | nil => simp
    | cons b m =>
      have e : l = [] := by simpa using h
      have f : m = [] := by simpa using k
      simp [e,f,Family.W_two,map_sub,map_smul,act_right]

theorem act_product (Z : A) (F : Family ι A) {P Q : Block ι}
    (h : P.Degree 1) (k : Q.Degree 1) :
    act Z ((P.prod Q).wick F) = act Z (P.wick F * Q.wick F) := by
  simp only [Block.wick,Block.prod,Finset.sum_product,Finset.sum_mul,Finset.mul_sum,
    map_sum,map_smul,Complex.ofReal_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  rw [act_two Z F _ _ (h i hi) (k j hj),smul_mul_assoc,mul_smul_comm,smul_smul,map_smul]

open SplitADM

def axisBlock (s : Cell n) (b : Bool) (i j : I) : Chart n Slot :=
  ((Block.atom 1 [(s,(i,j),b)]).plus (Block.atom 1 [(s,(j,i),b)])).scale (1/2)

def tensor (F : Family (Addr n Slot) A) (s : Cell n) (b : Bool) (i j : I) :=
  (1/2:ℂ) • (F.φ (s,(i,j),b) + F.φ (s,(j,i),b))

theorem axis_eval (s : Cell n) (b : Bool) (i j : I) (x : Raw n) :
    (axisBlock s b i j).eval x = 1/2 * (x (s,(i,j),b) + x (s,(j,i),b)) := by
  simp [axisBlock,mono]

theorem axis_wick (s : Cell n) (b : Bool) (i j : I) (F : Family (Addr n Slot) A) :
    (axisBlock s b i j).wick F = tensor F s b i j := by simp [axisBlock,tensor]

theorem axis_deg (s : Cell n) (b : Bool) (i j : I) : (axisBlock s b i j).Degree 1 := by
  unfold axisBlock
  apply Block.Degree.scale
  exact (Block.deg_atom (d:=1) _ (by simp)).plus (Block.deg_atom (d:=1) _ (by simp))

theorem pair_action (U : A) (F : Family (Addr n Slot) A) (s t : Cell n) (b : Bool)
    (i j k l : I) :
    act U (((axisBlock s true i j).prod (axisBlock t b k l)).wick F) =
      act U (tensor F s true i j * tensor F t b k l) := by
  rw [act_product U F (axis_deg _ _ _ _) (axis_deg _ _ _ _),axis_wick,axis_wick]

def flatBlock (s : Cell n) : Chart n Slot :=
  Block.collect univ fun i : I => Block.collect univ fun j : I =>
    ((axisBlock s true i j).prod (axisBlock s true i j)).plus
      (((axisBlock s true i i).prod (axisBlock s true j j)).scale (-(1/2)))

theorem eval_flatBlock (s : Cell n) (x : Raw n) :
    (flatBlock s).eval x = flat (momentumAt x s) := by
  simp only [flatBlock,Block.eval_collect,Block.eval_plus,Block.eval_scale,Block.eval_prod,
    axis_eval,momentumAt,flat,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [neg_mul,←sub_eq_add_neg,←Finset.sum_mul]
  simp only [←Finset.mul_sum,Finset.sum_add_distrib]

#print axioms act_two
#print axioms act_product
#print axioms axis_eval
#print axioms axis_wick
#print axioms axis_deg
#print axioms pair_action
#print axioms eval_flatBlock

end ADM.Split.Repeat
