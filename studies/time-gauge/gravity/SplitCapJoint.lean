import SplitCapBase
import SplitJoint

/-! # Ordered products of compressed ADM normals -/
noncomputable section
namespace ADM.Split.Finite
open SplitWick TorusSpace Filter
open SplitWick.Wave.Cube (Frequency)
open SplitADM (Slot normal)
open Moment (CellPoly speed variance)
open scoped InnerProductSpace Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A


/-- Ordered multiplication at the microscopic scale. -/
def scaled (f : R) := Recovery.rescale speed (normalCut f)
def product (l : List R) (j : ℕ) := (l.map fun f => scaled f j).prod

private theorem scaled_prod (l : List R) (z : ℂ) (A : R → Grid.Op Frequency Slot) :
    (l.map fun f => z • A f).prod = z^l.length • (l.map A).prod := by
  induction l with
  | nil => simp
  | cons f l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,ih,List.length_cons,
      smul_mul_assoc,mul_smul_comm,smul_smul,pow_succ']

theorem product_eq (l : List R) (v : CellPoly) :
    ∀ᶠ j in atTop, product l j v = Moment.jointProduct l j v := by
  filter_upwards [FiniteCut.eventually_product (l.map normal) v] with j hj
  simp only [List.map_map,Function.comp_def] at hj
  simp only [product,Moment.jointProduct,scaled,Moment.A_eq,Recovery.rescale,normalCut,
    scaled_prod,LinearMap.smul_apply,hj]

theorem ordered (l : List R) (u v : CellPoly) :
    Tendsto (fun j => Grid.gram u (product l j v)) atTop
      (𝓝 (Moment.joint l * Grid.gram u v)) := by
  refine (Moment.jointProduct_limit l u v).congr' ?_
  filter_upwards [product_eq l v] with j hj
  exact congrArg (Grid.gram u) hj.symm

theorem ordered_pair (l m : List R) (u v : CellPoly) :
    Tendsto (fun j => Grid.gram (product l j u) (product m j v)) atTop
      (𝓝 (Moment.joint (l.reverse ++ m) * Grid.gram u v)) := by
  refine (Moment.jointProduct_gram_limit l m u v).congr' ?_
  filter_upwards [product_eq l u,product_eq m v] with j hj hk
  rw [hj,hk]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {J : CellPoly → H}

theorem perm_strong (hJ : Recovery.Realizes J) {l m : List R} (hp : l.Perm m) (v : CellPoly) :
    Tendsto (fun j => J ((product l j - product m j) v)) atTop (𝓝 0) := by
  refine (Moment.joint_perm_strong hJ.inner hp v).congr' ?_
  filter_upwards [product_eq l v,product_eq m v] with j hj hk
  rw [LinearMap.sub_apply,LinearMap.sub_apply,hj,hk]

theorem commutator_strong (hJ : Recovery.Realizes J) (l r : List R) (f g : R) (v : CellPoly) :
    Tendsto (fun j => J ((product l j *
      (scaled f j * scaled g j - scaled g j * scaled f j) * product r j) v)) atTop (𝓝 0) := by
  have he (j : ℕ) : product l j * (scaled f j * scaled g j - scaled g j * scaled f j) *
      product r j = product (l ++ f::g::r) j - product (l ++ g::f::r) j := by
    simp only [product,mul_sub,sub_mul,List.map_append,List.map_cons,List.prod_append,
      List.prod_cons,mul_assoc]
  simp only [he]
  exact perm_strong hJ ((List.Perm.swap g f r).append_left l) v

#print axioms scaled
#print axioms product
#print axioms product_eq
#print axioms ordered
#print axioms ordered_pair
#print axioms perm_strong
#print axioms commutator_strong
end ADM.Split.Finite
