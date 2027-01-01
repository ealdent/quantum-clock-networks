import SplitPathBase
import SplitPathBinomial

/-! # Arbitrarily ordered normalized words can be sorted on each fixed test state -/
noncomputable section
namespace ADM.Split.Finite
open SplitWick TorusSpace Filter Finset
open SplitWick.Wave.Cube (Frequency)
open SplitADM (Slot normal)
open Moment (CellPoly speed variance)
open scoped InnerProductSpace Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

open SplitLimit

open Path

theorem operators_perm {l m : List R} (hp : l.Perm m) (v : CellPoly) :
    Tendsto (fun j => (operators embed l j - operators embed m j) (embed v)) atTop
      (𝓝 0) := by
  simpa only [ContinuousLinearMap.sub_apply,operators_test realizes,LinearMap.sub_apply,map_sub]
    using perm_strong realizes hp v

theorem power_commute (l r : List R) (g h : R) (n : ℕ) (v : CellPoly) :
    Tendsto (fun j => (operators embed l j *
      (normalized embed g j * normalized embed h j ^ n -
       normalized embed h j ^ n * normalized embed g j) *
        operators embed r j) (embed v)) atTop (𝓝 0) := by
  have hp : ([g] ++ List.replicate n h).Perm (List.replicate n h ++ [g]) :=
    List.perm_append_comm
  simpa only [operators,List.map_append,List.prod_append,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,List.map_replicate,List.prod_replicate,mul_sub,
    sub_mul,mul_assoc] using operators_perm ((hp.append_left l).append_right r) v

def defect (f g : R) (j n : ℕ) : Slice.Pair.Op Space :=
  normalized embed (f+g) j ^ n - sorted (normalized embed f j) (normalized embed g j) n

private theorem defect_step (f g : R) (j n : ℕ) :
    defect f g j (n+1) = normalized embed f j * defect f g j n +
      defect f g j n * normalized embed g j +
        (normalized embed g j * normalized embed (f+g) j ^ n -
          normalized embed (f+g) j ^ n * normalized embed g j) := by
  simp only [defect,normalized_add,sorted_succ,pow_succ' (normalized embed f j +
    normalized embed g j) n,add_mul,mul_sub,sub_mul]
  abel

private theorem ops_left (l : List R) (f : R) (j : ℕ) :
    operators embed (l ++ [f]) j = operators embed l j * normalized embed f j := by
  simp only [operators,List.map_append,List.prod_append,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one]

private theorem ops_right (r : List R) (g : R) (j : ℕ) :
    operators embed (g :: r) j = normalized embed g j * operators embed r j := by
  simp only [operators,List.map_cons,List.prod_cons]

theorem defect_context (f g : R) (n : ℕ) (l r : List R) (v : CellPoly) :
    Tendsto (fun j => (operators embed l j * defect f g j n * operators embed r j)
      (embed v)) atTop (𝓝 0) := by
  induction n generalizing l r with
  | zero => simp [defect,sorted_zero]
  | succ n ih =>
    have hh := ((ih (l++[f]) r).add (ih l (g::r))).add (power_commute l r g (f+g) n v)
    simpa only [defect_step,ops_left,ops_right,mul_add,add_mul,mul_assoc,
      ContinuousLinearMap.add_apply,zero_add] using hh

theorem defect_limit (f g : R) (n : ℕ) (v : CellPoly) :
    Tendsto (fun j => defect f g j n (embed v)) atTop (𝓝 0) := by
  simpa only [operators,List.map_nil,List.prod_nil,mul_one,one_mul]
    using defect_context f g n [] [] v

theorem section_limit (f g : R) (n : ℕ) (v : CellPoly) :
    Tendsto (fun j => sectionOp (normalized embed (f+g) j) n (embed v) -
      triangle (normalized embed f j) (normalized embed g j) n (embed v)) atTop (𝓝 0) := by
  have hh := tendsto_finset_sum (range n)
    (fun k _ => (defect_limit f g k v).const_smul (coefficient k))
  simpa only [sectionOp,triangle_sorted,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,←sum_sub_distrib,←smul_sub,defect,
    ContinuousLinearMap.sub_apply,smul_zero,sum_const_zero] using hh

#print axioms operators_perm
#print axioms power_commute
#print axioms defect
#print axioms defect_context
#print axioms defect_limit
#print axioms section_limit
end ADM.Split.Finite
