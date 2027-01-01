import SplitJointCompare

/-! # Joint moments of ordered products of distinct normalized normals -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

open SplitADM
open SplitWick.Wave.Cube (Frequency side)
open Grid (gram)
attribute [local irreducible] kinetic potential cell A

variable {k : ℕ}

private theorem side_error_zero {z : ℕ → ℂ} {D : ℝ}
    (h : ∀ j, ‖z j‖ ≤ D / (side j:ℝ)) :
    Tendsto z atTop (𝓝 0) := by
  have hs : Tendsto (fun j => (side j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Wave.Cube.side_tendsto
  exact squeeze_zero_norm h ((tendsto_const_nhds (x:=D)).div_atTop hs)

/-- Ordered mixed moments at the fluctuation scale. No symmetrization of
the cutoff product is used. -/
theorem joint_limit (f : Fin k → R) (u v : CellPoly) :
    Tendsto (fun j => gram u ((List.ofFn fun i => A (f i) j).prod v)) atTop
      (𝓝 (joint (List.ofFn f) * gram u v)) := by
  obtain ⟨_,_,h⟩ := compare_joint f u v
  simpa only [sub_add_cancel,zero_add] using
    (side_error_zero h).add ((siteJoint_limit f).mul_const (gram u v))

theorem joint_normal_limit (f : Fin k → R) (u v : CellPoly) :
    Tendsto (fun j => gram u ((List.ofFn fun i =>
      Recovery.rescale speed (W.action (normal (f i))) j).prod v)) atTop
      (𝓝 (joint (List.ofFn f) * gram u v)) := by
  simpa only [A_eq] using joint_limit f u v

theorem joint_permuted_limit (f : Fin k → R) (σ : Equiv.Perm (Fin k)) (u v : CellPoly) :
    Tendsto (fun j => gram u ((List.ofFn fun i => A (f (σ i)) j).prod v)) atTop
      (𝓝 (joint (List.ofFn f) * gram u v)) := by
  rw [←joint_perm (σ.ofFn_comp_perm f)]
  exact joint_limit (f ∘ σ) u v

/-- Ordered product in list notation, so arbitrary left and right contexts
can be appended without conversions between finite index types. -/
def jointProduct (l : List R) (j : ℕ) := (l.map fun f => A f j).prod

theorem jointProduct_append (l m : List R) (j : ℕ) :
    jointProduct (l ++ m) j = jointProduct l j * jointProduct m j := by
  rw [jointProduct,List.map_append,List.prod_append]
  rfl

private theorem jointProduct_get (l : List R) (j : ℕ) :
    jointProduct l j = (List.ofFn fun i => A (l.get i) j).prod := by
  change _ = (List.ofFn ((fun f => A f j) ∘ l.get)).prod
  rw [←List.map_ofFn,List.ofFn_get]
  rfl

theorem jointProduct_limit (l : List R) (u v : CellPoly) :
    Tendsto (fun j => gram u (jointProduct l j v)) atTop (𝓝 (joint l * gram u v)) := by
  simpa only [List.ofFn_get,jointProduct_get] using joint_limit l.get u v

private theorem compare_list (l : List R) (u v : CellPoly) :
    ∃ D : ℝ, 0 < D ∧ ∀ j,
      ‖gram u (jointProduct l j v) - siteJoint j l * gram u v‖ ≤ D / (side j:ℝ) := by
  simpa only [List.ofFn_get,jointProduct_get] using compare_joint l.get u v

/-- Changing the order of a fixed product changes its polynomial matrix
elements by at most a constant times the inverse grid side length. -/
theorem joint_perm_bound {l m : List R} (hp : l.Perm m) (u v : CellPoly) :
    ∃ D : ℝ, 0 < D ∧ ∀ j,
      ‖gram u (jointProduct l j v) - gram u (jointProduct m j v)‖ ≤ D / (side j:ℝ) := by
  obtain ⟨B,hB,hb⟩ := compare_list l u v
  obtain ⟨C,hC,hc⟩ := compare_list m u v
  refine ⟨B+C,add_pos hB hC,fun j => ?_⟩
  have he := hb j
  rw [(siteJoint_symmetric j).perm hp] at he
  rw [add_div,←sub_sub_sub_cancel_right _ _ (siteJoint j m * gram u v)]
  exact (norm_sub_le _ _).trans (add_le_add he (hc j))

theorem joint_perm_zero {l m : List R} (hp : l.Perm m) (u v : CellPoly) :
    Tendsto (fun j => gram u (jointProduct l j v) - gram u (jointProduct m j v))
      atTop (𝓝 0) := by
  obtain ⟨_,_,h⟩ := joint_perm_bound hp u v
  exact side_error_zero h

theorem joint_commutator_bound (l r : List R) (f g : R) (u v : CellPoly) :
    ∃ D : ℝ, 0 < D ∧ ∀ j, ‖gram u ((jointProduct l j *
      (A f j * A g j - A g j * A f j) * jointProduct r j) v)‖ ≤ D / (side j:ℝ) := by
  obtain ⟨B,hB,h⟩ := joint_perm_bound ((List.Perm.swap g f r).append_left l) u v
  refine ⟨B,hB,fun j => ?_⟩
  rw [←Cloud.test_apply,mul_sub,sub_mul,map_sub]
  simpa only [jointProduct,List.map_append,List.prod_append,List.map_cons,List.prod_cons,
    mul_assoc,Cloud.test_apply] using h j

/-- A commutator inserted between arbitrary fixed products has zero limiting
matrix elements at the fluctuation scale. -/
theorem joint_commutator_zero (l r : List R) (f g : R) (u v : CellPoly) :
    Tendsto (fun j => gram u ((jointProduct l j *
      (A f j * A g j - A g j * A f j) * jointProduct r j) v)) atTop (𝓝 0) := by
  obtain ⟨_,_,h⟩ := joint_commutator_bound l r f g u v
  exact side_error_zero h

#print axioms joint_limit
#print axioms joint_normal_limit
#print axioms joint_permuted_limit
#print axioms jointProduct
#print axioms jointProduct_append
#print axioms jointProduct_limit
#print axioms joint_perm_bound
#print axioms joint_perm_zero
#print axioms joint_commutator_bound
#print axioms joint_commutator_zero
end ADM.Split.Moment
