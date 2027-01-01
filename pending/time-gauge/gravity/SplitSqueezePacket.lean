import SplitSqueezeDegree

/-! # The separated response is insensitive to a change of momentum width -/
noncomputable section
namespace ADM.Split.Squeeze
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

def state (n : ℕ) (d r : ℝ) : Repeat.State := (grid n (normal 1)).wick (system n d r) 1

theorem split (n : ℕ) (d r : ℝ) :
    state n d r = (r:ℂ)^2 • value n d kinetic + value n d potential := by
  have h : (grid n (normal 1)).wick (system n d r) =
      (grid n kinetic).wick (system n d r) + (grid n potential).wick (system n d r) := by
    rw [←Block.wick_plus]
    apply wick_ext
    intro v
    simp only [grid,normal,Block.eval_plus,Block.eval_collect,Block.eval_scale,expand,
      Block.eval_prod,Block.eval_atom,mono,List.map_nil,List.prod_nil,sample,map_one,one_mul,
      mul_one,Finset.sum_add_distrib,mul_add]
  rw [state,h,scaled_grid d r kinetic (r^2) (fun x => scalesK x r),
    scaled_grid d r potential 1 (fun x => scalesV x r),Complex.ofReal_one,one_smul,
    Complex.ofReal_pow,LinearMap.add_apply,LinearMap.smul_apply]
  rfl

theorem same (n : ℕ) (d : ℝ) : state n d 1 = displacedNormal n d 1 := by
  rw [split,Complex.ofReal_one,one_pow,one_smul,unweighted]

theorem packet_local (hn : 20 ≤ n) (d : ℝ) (x s : Cell n)
    {l : List (Addr n Slot)} (h : central s l) :
    Grid.gram (packet x) ((Semi.displaced (Fock n) (diagStep n) d).W l 1) = 0 := by
  let Y := (Semi.displaced (Fock n) (diagStep n) d).W l
  rw [packet_read]

  have drop (a b : Cell n) (hab : a ≠ b) (ha : s ≠ a) :
      vacuum (test a * (test b * Y)) = 0 := by
    have off : ∀ u ∈ l, u.1 ≠ a := fun u hu => (h u hu).trans_ne ha
    have qz : Repeat.act (test a) Y = 0 := test_elsewhere _ _ _ off
    have pz : Repeat.act (minusP a) Y = 0 := minusP_elsewhere _ _ _ off
    apply spectator
    · rw [act_mul,test_self,qz,zero_mul,mul_zero,zero_add]
    · rw [act_mul,minusP_test _ _ hab,pz,zero_mul,mul_zero,zero_add]
  by_cases hs : s = x
  · rw [←mul_assoc,swap_of_zero (test_self (jump x) x),mul_assoc]
    exact drop _ _ (FlatPair.different hn x).symm (hs.trans_ne (FlatPair.different hn x))
  exact drop _ _ (FlatPair.different hn x) hs

theorem packet_kinetic (hn : 20 ≤ n) (d : ℝ) (x : Cell n) :
    Grid.gram (packet x) (value n d kinetic) = 0 := by
  let L : Repeat.End →ₗ[ℂ] ℂ := {
    toFun := fun X => Grid.gram (packet x) (X 1)
    map_add' := fun _ _ => Grid.gram_add_right _ _ _
    map_smul' := fun _ _ => Grid.gram_smul_right _ _ _ }
  change L ((grid n kinetic).wick (Semi.displaced (Fock n) (diagStep n) d)) = 0
  rw [grid,Block.wick_scale,map_smul,Block.wick_collect,map_sum]
  apply smul_eq_zero_of_right
  apply sum_eq_zero
  intro s _
  rw [Block.wick,map_sum]
  apply sum_eq_zero
  intro i hi
  rw [map_smul]
  by_cases hc : (expand n kinetic s).c i = 0
  · rw [hc,Complex.ofReal_zero,zero_smul]
  exact smul_eq_zero_of_right _ (packet_local hn d x s (fit_kinetic s i hi hc))

theorem lower (hn : 20 ≤ n) (d r : ℝ) (c : ℂ) :
    prefactor * cost n d ≤ ‖Finite.embed (state n d r - c • (1:Repeat.State))‖ := by
  let v := value n d kinetic - (r:ℂ)^2 • value n d kinetic + c • (1:Repeat.State)
  have h : state n d r - c • (1:Repeat.State) = displacedNormal n d 1 - v := by
    rw [split,unweighted]
    unfold v
    abel
  rw [h]
  apply lower_for hn d
  intro x
  simp only [v,Grid.gram_add_right,Energy.gram_sub,Grid.gram_smul_right,packet_kinetic hn,
    vacuum_packet hn,mul_zero,sub_zero,add_zero]

#print axioms split
#print axioms same
#print axioms packet_local
#print axioms packet_kinetic
#print axioms lower

end ADM.Split.Squeeze
