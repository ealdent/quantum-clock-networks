import SplitPathList

/-! # Gaussian matrix elements and overlaps for ordered paths -/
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


theorem D_matrix (f : R) (x y : Space) :
    Tendsto (fun j => ⟪x,D f j 1 y⟫_ℂ) atTop
      (𝓝 ((Real.exp (-variance f / 2) : ℂ) * ⟪x,y⟫_ℂ)) := by
  simpa only [D,Recovery.phase,Pi.zero_apply,Complex.ofReal_zero,neg_zero,zero_mul,
    Complex.exp_zero,one_mul,one_pow,mul_one] using
    fock_matrix f 0 (tendsto_const_nhds (x:=(1:ℝ))) x y

theorem path_matrix (p : List (R × ℝ)) (x y : Space) :
    Tendsto (fun j => ⟪x,pathOp p j y⟫_ℂ) atTop
      (𝓝 ((Real.exp (-variance (effective p) / 2) : ℂ) * ⟪x,y⟫_ℂ)) := by
  have h : Tendsto (fun j => pathOp p j y - D (effective p) j 1 y) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (path_limit p y)
  have ht := (tendsto_const_nhds (x:=x)).inner (𝕜:=ℂ) h
  simpa only [inner_sub_right,sub_add_cancel,inner_zero_right,zero_add] using
    ht.add (D_matrix (effective p) x y)

/-- The inverse word reverses the order and all durations. -/
def inversePath (p : List (R × ℝ)) : List (R × ℝ) := p.reverse.map fun a => (a.1,-a.2)

theorem effective_inverse (p : List (R × ℝ)) : effective (inversePath p) = -effective p := by
  induction p with
  | nil => simp [effective,inversePath]
  | cons a p ih =>
    rw [show inversePath (a::p) = inversePath p ++ [(a.1,-a.2)] by
      simp only [inversePath,List.reverse_cons,List.map_append,List.map_cons,List.map_nil]]
    rw [effective_append,ih]
    simp only [effective,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,neg_smul,neg_add_rev]

theorem path_inner (p : List (R × ℝ)) (j : ℕ) (x y : Space) :
    ⟪pathOp p j x,y⟫_ℂ = ⟪x,pathOp (inversePath p) j y⟫_ℂ := by
  induction p generalizing y with
  | nil => simp [pathOp,inversePath]
  | cons a p ih =>
    rw [show inversePath (a::p) = inversePath p ++ [(a.1,-a.2)] by
      simp only [inversePath,List.reverse_cons,List.map_append,List.map_cons,List.map_nil]]
    rw [path_append,show pathOp [(a.1,-a.2)] j = D a.1 j (-a.2) by
      simp only [pathOp,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]]
    rw [show pathOp (a::p) j = D a.1 j a.2 * pathOp p j by
      simp only [pathOp,List.map_cons,List.prod_cons],ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,←ih,←(D_law a.1 j).reverse_inner,neg_neg]

theorem path_overlap (p q : List (R × ℝ)) (x y : Space) :
    Tendsto (fun j => ⟪pathOp p j x,pathOp q j y⟫_ℂ) atTop
      (𝓝 ((Real.exp (-variance (effective q - effective p) / 2) : ℂ) * ⟪x,y⟫_ℂ)) := by
  simpa only [path_inner,path_append,ContinuousLinearMap.mul_apply,effective_append,
    effective_inverse,sub_eq_add_neg,add_comm] using path_matrix (inversePath p ++ q) x y

#print axioms D_matrix
#print axioms path_matrix
#print axioms inversePath
#print axioms effective_inverse
#print axioms path_inner
#print axioms path_overlap
end ADM.Split.Finite
