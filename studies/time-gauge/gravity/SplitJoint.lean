import SplitJointLimit

/-! # Reordering and commutators on fixed polynomial vectors -/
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

open scoped InnerProductSpace

private theorem jointProduct_cons (f : R) (l : List R) (j : ℕ) :
    jointProduct (f::l) j = A f j * jointProduct l j := rfl

/-- Move the factors in the first slot to the second, in reverse order. -/
theorem jointProduct_gram (l m : List R) (j : ℕ) (u v : CellPoly) :
    gram (jointProduct l j u) (jointProduct m j v) =
      gram u (jointProduct (l.reverse ++ m) j v) := by
  induction l generalizing m with
  | nil => rfl
  | cons f l ih =>
    rw [jointProduct_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    change gram (A f j (jointProduct l j u)) _ = _
    rw [symmetric f j]
    exact ih (f::m)

theorem jointProduct_gram_limit (l m : List R) (u v : CellPoly) :
    Tendsto (fun j => gram (jointProduct l j u) (jointProduct m j v)) atTop
      (𝓝 (joint (l.reverse ++ m) * gram u v)) := by
  simp only [jointProduct_gram]
  exact jointProduct_limit _ _ _

private theorem gram_difference (U Y : Grid.Op Frequency Slot) (v : CellPoly) :
    gram ((U-Y) v) ((U-Y) v) =
      (gram (U v) (U v) - gram (U v) (Y v)) -
        (gram (Y v) (U v) - gram (Y v) (Y v)) := by
  have hr (u : CellPoly) : gram u ((U-Y) v) = gram u (U v) - gram u (Y v) :=
    map_sub (Cloud.test u v) _ _
  rw [←Grid.gram_symm,hr,map_sub,Grid.gram_symm,Grid.gram_symm,hr,hr]

/-- Reordering a fixed product changes its value on a fixed polynomial
vector by a vector whose squared norm is at most D divided by the grid side. -/
theorem joint_perm_mass_bound {l m : List R} (hp : l.Perm m) (v : CellPoly) :
    ∃ D : ℝ, 0 < D ∧ ∀ j, Energy.mass ((jointProduct l j - jointProduct m j) v) ≤
      D / (side j:ℝ) := by
  obtain ⟨B,hB,hb⟩ := joint_perm_bound (hp.append_left l.reverse) v v
  obtain ⟨C,hC,hc⟩ := joint_perm_bound (hp.append_left m.reverse) v v
  refine ⟨B+C,add_pos hB hC,fun j => ?_⟩
  rw [Energy.mass,gram_difference,add_div]
  simp only [jointProduct_gram]
  exact (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans (add_le_add (hb j) (hc j)))

private theorem insert_swap (l r : List R) (f g : R) (j : ℕ) :
    jointProduct l j * (A f j * A g j - A g j * A f j) * jointProduct r j =
      jointProduct (l ++ f::g::r) j - jointProduct (l ++ g::f::r) j := by
  simp only [mul_sub,sub_mul,jointProduct_append,jointProduct_cons,mul_assoc]

theorem joint_commutator_mass_bound (l r : List R) (f g : R) (v : CellPoly) :
    ∃ D : ℝ, 0 < D ∧ ∀ j, Energy.mass ((jointProduct l j *
      (A f j * A g j - A g j * A f j) * jointProduct r j) v) ≤ D / (side j:ℝ) := by
  simp only [insert_swap]
  exact joint_perm_mass_bound ((List.Perm.swap g f r).append_left l) v

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {J : CellPoly → H}

theorem joint_perm_strong (hJ : ∀ u v, ⟪J u,J v⟫_ℂ = gram u v)
    {l m : List R} (hp : l.Perm m) (v : CellPoly) :
    Tendsto (fun j => J ((jointProduct l j - jointProduct m j) v)) atTop (𝓝 0) := by
  obtain ⟨D,_,h⟩ := joint_perm_mass_bound hp v
  have hs : Tendsto (fun j => (side j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Wave.Cube.side_tendsto
  have hm := squeeze_zero (fun j => Energy.mass_nonneg _) h
    ((tendsto_const_nhds (x:=D)).div_atTop hs)
  have he (w : CellPoly) : Energy.mass w = ‖J w‖^2 := by
    rw [Energy.mass,←hJ]
    exact inner_self_eq_norm_sq (𝕜:=ℂ) _
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [he,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hm.sqrt

/-- Even with fixed factors on both sides, the commutator goes to zero in
norm on each fixed polynomial vector in any inner-product realization. -/
theorem joint_commutator_strong (hJ : ∀ u v, ⟪J u,J v⟫_ℂ = gram u v)
    (l r : List R) (f g : R) (v : CellPoly) :
    Tendsto (fun j => J ((jointProduct l j *
      (A f j * A g j - A g j * A f j) * jointProduct r j) v)) atTop (𝓝 0) := by
  simp only [insert_swap]
  exact joint_perm_strong hJ ((List.Perm.swap g f r).append_left l) v

#print axioms jointProduct_gram
#print axioms jointProduct_gram_limit
#print axioms joint_perm_mass_bound
#print axioms joint_commutator_mass_bound
#print axioms joint_perm_strong
#print axioms joint_commutator_strong
end ADM.Split.Moment
