import SplitAxialDataSmooth

/-! Exact continuum normals for arbitrary smooth periodic polarizations. -/
noncomputable section
namespace ADM.Split.AxialData
open SplitLimit TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ}

theorem density_value (p : ℝ) (v a b : R) (t : ℝ) (x : Point) :
    eval x (density chart (metric (smoothGeneral p v a b t))
      (momentum (smoothGeneral p v a b t))) =
      t ^ 2 * (p ^ 2 / 2 - p * eval x v + 2 * ((eval x a) ^ 2 + (eval x b) ^ 2)) := by
  rw [metric_smoothGeneral, momentum_smoothGeneral, tensor_density]
  simp only [half, map_mul, map_add, map_sub, map_pow, map_ofNat, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem density_iff {p : ℝ} (hp : p ≠ 0) (v a b : R) (t : ℝ) :
    density chart (metric (smoothGeneral p v a b t))
      (momentum (smoothGeneral p v a b t)) = 0 ↔
      t = 0 ∨ v = smoothTrace p a b := by
  constructor
  · intro h
    by_cases ht : t = 0
    · exact Or.inl ht
    right
    apply eval_ext
    intro x
    have he := congrArg (eval x) h
    rw [density_value, map_zero, scaled_iff hp] at he
    rw [eval_smoothTrace]
    exact he.resolve_left ht
  · intro h
    apply eval_ext
    intro x
    rw [density_value, map_zero, scaled_iff hp, ← eval_smoothTrace]
    exact h.imp_right (congrArg (eval x))

theorem smooth_density {p : ℝ} (hp : p ≠ 0) (a b : R) (t : ℝ) :
    density chart (metric (smooth p a b t)) (momentum (smooth p a b t)) = 0 :=
  (density_iff hp (smoothTrace p a b) a b t).mpr (Or.inr rfl)

theorem edge_eq (z : Data) (f : R) : val z (Laplace.normalEdge f) = val z (normal f) := by
  unfold SplitADM.val
  rw [← Expr.value_erase, Laplace.erase_normal, Expr.value_erase]

theorem smooth_normal {p : ℝ} (hp : p ≠ 0) (a b : R) (t : ℝ) (f : R) :
    val (smooth p a b t) (normal f) = 0 := by
  rw [val_normal, smooth_density hp, mul_zero]

theorem smooth_normalEdge {p : ℝ} (hp : p ≠ 0) (a b : R) (t : ℝ) (f : R) :
    val (smooth p a b t) (Laplace.normalEdge f) = 0 := by
  rw [edge_eq, smooth_normal hp]

/-- Testing against every smooth lapse detects the full continuum density. -/
theorem gen_zero_iff (z : Data) :
    (∀ f : R, gen (normal f) z = 0) ↔ density chart (metric z) (momentum z) = 0 := by
  simp only [gen, val_normal]
  constructor
  · intro h
    let g := density chart (metric z) (momentum z)
    change g = 0
    apply eval_ext
    intro x
    rw [map_zero]
    by_contra hn
    have hpos := avg_pos_of_point (g * g)
      (fun y => by rw [map_mul]; exact mul_self_nonneg _) x
      (by rw [map_mul]; exact mul_self_pos.mpr hn)
    exact hpos.ne' (h g)
  · intro h f
    rw [h, mul_zero, map_zero]

theorem gen_iff {p : ℝ} (hp : p ≠ 0) (v a b : R) (t : ℝ) :
    (∀ f : R, gen (normal f) (smoothGeneral p v a b t) = 0) ↔
      t = 0 ∨ v = smoothTrace p a b := by
  rw [gen_zero_iff, density_iff hp]

theorem gen_edge_iff {p : ℝ} (hp : p ≠ 0) (v a b : R) (t : ℝ) :
    (∀ f : R, gen (Laplace.normalEdge f) (smoothGeneral p v a b t) = 0) ↔
      t = 0 ∨ v = smoothTrace p a b := by
  rw [← gen_iff hp v a b t]
  simp only [gen, edge_eq]

theorem continuum_normal {p : ℝ} (hp : p ≠ 0) (a b : R) (t : ℝ) (f : R) :
    (C f).continuum (smooth p a b t) = 0 :=
  (gen_zero_iff _).mpr (smooth_density hp a b t) f

theorem continuum_normalEdge {p : ℝ} (hp : p ≠ 0) (a b : R) (t : ℝ) (f : R) :
    (Laplace.CE f).continuum (smooth p a b t) = 0 := by
  rw [Laplace.continuum, continuum_normal hp]

#print axioms density_value
#print axioms density_iff
#print axioms smooth_density
#print axioms edge_eq
#print axioms smooth_normal
#print axioms smooth_normalEdge
#print axioms gen_zero_iff
#print axioms gen_iff
#print axioms gen_edge_iff
#print axioms continuum_normal
#print axioms continuum_normalEdge

end ADM.Split.AxialData
