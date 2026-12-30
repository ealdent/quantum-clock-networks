import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/- **One operator for every observable.** An observable `X` of the geometry is known only on states made by finitely many letters. This file makes from it the bounded operator `(1 + |X|²)⁻¹` on the whole Hilbert space, by a projection onto the graph of `X`. No choice is needed for this. If `X` acts on a state nearly like the number `x`, this operator acts nearly like `(1 + |x|²)⁻¹`. -/
namespace Reciprocal
open Topology
open scoped InnerProductSpace ComplexConjugate

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Two copies of the space. -/
abbrev Pairs (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := PiLp 2 fun _ : Fin 2 => H

omit [CompleteSpace H] in
theorem pairs_inner (p q : Pairs H) : ⟪p, q⟫_ℂ = ⟪p 0, q 0⟫_ℂ + ⟪p 1, q 1⟫_ℂ := by rw [PiLp.inner_apply, Fin.sum_univ_two]

/-- A state together with what the observable makes of it. -/
noncomputable def both (ι : E →ₗᵢ[ℂ] H) (X : E →ₗ[ℂ] H) : E →ₗ[ℂ] Pairs H where
  toFun v := WithLp.toLp 2 ![ι v, X v]
  map_add' v w := by
    ext i
    fin_cases i <;> simp
  map_smul' k v := by
    ext i
    fin_cases i <;> simp

/-- The graph of the observable, with its limit points. -/
noncomputable def graph (ι : E →ₗᵢ[ℂ] H) (X : E →ₗ[ℂ] H) : Submodule ℂ (Pairs H) := (LinearMap.range (both ι X)).topologicalClosure

instance (ι : E →ₗᵢ[ℂ] H) (X : E →ₗ[ℂ] H) : CompleteSpace (graph ι X) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The states as pairs with zero in the second place. -/
noncomputable def front : H →L[ℂ] Pairs H :=
  LinearMap.mkContinuous { toFun := fun h => WithLp.toLp 2 ![h, 0], map_add' := fun v w => by ext i; fin_cases i <;> simp, map_smul' := fun k v => by ext i; fin_cases i <;> simp } 1 fun h => by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp

/-- The pair of a state, pressed onto the graph. -/
noncomputable def press (ι : E →ₗᵢ[ℂ] H) (X : E →ₗ[ℂ] H) : H →L[ℂ] Pairs H := (graph ι X).starProjection ∘L front

/-- **The operator `(1 + |X|²)⁻¹`.** -/
noncomputable def under (ι : E →ₗᵢ[ℂ] H) (X : E →ₗ[ℂ] H) : H →L[ℂ] H := ContinuousLinearMap.adjoint (press ι X) ∘L press ι X

variable (ι : E →ₗᵢ[ℂ] H) (X : E →ₗ[ℂ] H)

omit [CompleteSpace H] in
theorem front_norm (h : H) : ‖front h‖ ≤ ‖h‖ := by
  have := (front (H := H)).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) h
  rwa [one_mul] at this

theorem press_norm (h : H) : ‖press ι X h‖ ≤ ‖h‖ := ((graph ι X).norm_starProjection_apply_le _).trans (front_norm h)

theorem under_inner (h k : H) : ⟪under ι X h, k⟫_ℂ = ⟪press ι X h, press ι X k⟫_ℂ := by rw [under, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]

/-- It is symmetric. -/
theorem under_self : IsSelfAdjoint (under ι X) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro h k
  show ⟪under ι X h, k⟫_ℂ = ⟪h, under ι X k⟫_ℂ
  rw [under_inner, ← inner_conj_symm h, under_inner, inner_conj_symm]

/-- It is not negative. -/
theorem under_pos (h : H) : 0 ≤ (⟪under ι X h, h⟫_ℂ).re := by
  rw [under_inner]
  exact inner_self_nonneg (𝕜 := ℂ) (x := press ι X h)

theorem press_twice (h : H) : (graph ι X).starProjection (press ι X h) = press ι X h := Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)

omit [CompleteSpace H] in
theorem first_norm (p : Pairs H) : ‖p 0‖ ≤ ‖p‖ := PiLp.norm_apply_le (p := 2) (β := fun _ : Fin 2 => H) p 0

omit [CompleteSpace H] in
theorem second_norm (p : Pairs H) : ‖p 1‖ ≤ ‖p‖ := PiLp.norm_apply_le (p := 2) (β := fun _ : Fin 2 => H) p 1

/-- It is the first place of the pair on the graph. -/
theorem under_first (h : H) : under ι X h = press ι X h 0 := by
  refine ext_inner_right ℂ fun k => ?_
  have e : press ι X k = (graph ι X).starProjection (front k) := rfl
  rw [under_inner, e, ← Submodule.inner_starProjection_left_eq_right, press_twice, pairs_inner]
  simp [front]

theorem under_norm (h : H) : ‖under ι X h‖ ≤ ‖h‖ := by
  rw [under_first]
  exact (first_norm _).trans (press_norm ι X h)

/-- **If `X` is nearly a number on a state, then so is the operator `(1 + |X|²)⁻¹`.** -/
theorem under_near {v : E} {m δ : ℝ} (m0 : 0 ≤ m) (δ0 : 0 ≤ δ) (h : ∀ w, ‖(m : ℂ) * ⟪ι w, ι v⟫_ℂ - ⟪X w, X v⟫_ℂ‖ ≤ δ * ‖both ι X w‖) : ‖under ι X (ι v) - ((1 + m)⁻¹ : ℝ) • ι v‖ ≤ δ := by
  let P := (graph ι X).starProjection
  let g : Pairs H := ((1 + m)⁻¹ : ℝ) • both ι X v
  let r : Pairs H := front (ι v) - g
  have m1 : 0 < 1 + m := by linarith
  have mem : ∀ w, both ι X w ∈ graph ι X := fun w => Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ w)
  have hg : g ∈ graph ι X := by
    show ((1 + m)⁻¹ : ℝ) • both ι X v ∈ _
    rw [← Complex.coe_smul]
    exact Submodule.smul_mem _ _ (mem v)
  have r0 : r 0 = ((1 + m)⁻¹ : ℝ) • ((m : ℂ) • ι v) := by
    show ι v - ((1 + m)⁻¹ : ℝ) • ι v = _
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul]
    nth_rewrite 1 [← one_smul ℂ (ι v)]
    rw [← sub_smul]
    congr 1
    push_cast
    have : (1 + m : ℂ) ≠ 0 := by exact_mod_cast m1.ne'
    field_simp
    ring
  have r1 : r 1 = ((1 + m)⁻¹ : ℝ) • (-X v) := by
    show 0 - ((1 + m)⁻¹ : ℝ) • X v = _
    rw [zero_sub, smul_neg]
  have one : ∀ w, ‖⟪both ι X w, r⟫_ℂ‖ ≤ δ * ‖both ι X w‖ := fun w => by
    have e : ⟪both ι X w, r⟫_ℂ = ((1 + m)⁻¹ : ℝ) * ((m : ℂ) * ⟪ι w, ι v⟫_ℂ - ⟪X w, X v⟫_ℂ) := by
      rw [pairs_inner, r0, r1, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_right, inner_smul_right, inner_smul_right, inner_neg_right]
      show _ * (_ * ⟪ι w, ι v⟫_ℂ) + _ * -⟪X w, X v⟫_ℂ = _
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr m1.le)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by linarith))).trans (h w)
  have all : ∀ a ∈ graph ι X, ‖⟪a, r⟫_ℂ‖ ≤ δ * ‖a‖ := fun a ha => by
    have cl : IsClosed {a : Pairs H | ‖⟪a, r⟫_ℂ‖ ≤ δ * ‖a‖} := isClosed_le (by fun_prop) (by fun_prop)
    refine closure_minimal (s := (LinearMap.range (both ι X) : Set (Pairs H))) ?_ cl ha
    rintro _ ⟨w, rfl⟩
    exact one w
  have p : P r = press ι X (ι v) - g := by
    show P (front (ι v) - g) = _
    rw [map_sub, Submodule.starProjection_eq_self_iff.mpr hg]
    rfl
  have n : ‖P r‖ ≤ δ := by
    have k := all (P r) (Submodule.starProjection_apply_mem _ _)
    have e : ⟪P r, r⟫_ℂ = ⟪P r, P r⟫_ℂ := by
      nth_rewrite 1 [show P r = P (P r) from (Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)).symm]
      exact Submodule.inner_starProjection_left_eq_right _ _ _
    rw [e, inner_self_eq_norm_sq_to_K] at k
    have k' : ‖P r‖ ^ 2 ≤ δ * ‖P r‖ := by simpa using k
    by_contra c
    push_neg at c
    nlinarith [δ0.trans_lt c]
  calc _ = ‖(P r) 0‖ := by rw [p, under_first]; rfl
    _ ≤ _ := (first_norm _).trans n

/-- **The same, from an observable and its adjoint.** -/
theorem under_sharp {Y : E →ₗ[ℂ] H} (adj : ∀ w v, ⟪X w, ι v⟫_ℂ = ⟪ι w, Y v⟫_ℂ) {v : E} {x : ℂ} {δ : ℝ} (hX : ‖X v - x • ι v‖ ≤ δ) (hY : ‖Y v - conj x • ι v‖ ≤ δ) : ‖under ι X (ι v) - ((1 + ‖x‖ ^ 2)⁻¹ : ℝ) • ι v‖ ≤ δ * (1 + ‖x‖) := by
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans hX
  refine under_near ι X (by positivity) (by positivity) fun w => ?_
  have e : ((‖x‖ ^ 2 : ℝ) : ℂ) * ⟪ι w, ι v⟫_ℂ - ⟪X w, X v⟫_ℂ = -(⟪X w, X v - x • ι v⟫_ℂ + x * ⟪ι w, Y v - conj x • ι v⟫_ℂ) := by
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, adj w v, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    ring
  rw [e, norm_neg]
  have a := (norm_inner_le_norm (𝕜 := ℂ) (X w) (X v - x • ι v)).trans (mul_le_mul (second_norm (both ι X w)) hX (norm_nonneg _) (norm_nonneg _))
  have b := (norm_inner_le_norm (𝕜 := ℂ) (ι w) (Y v - conj x • ι v)).trans (mul_le_mul (first_norm (both ι X w)) hY (norm_nonneg _) (norm_nonneg _))
  calc _ ≤ ‖both ι X w‖ * δ + ‖x‖ * (‖both ι X w‖ * δ) := (norm_add_le _ _).trans (add_le_add a (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left b (norm_nonneg _)))
    _ = _ := by ring

#print axioms pairs_inner
#print axioms front_norm
#print axioms press_norm
#print axioms under_inner
#print axioms under_self
#print axioms under_pos
#print axioms press_twice
#print axioms first_norm
#print axioms second_norm
#print axioms under_first
#print axioms under_norm
#print axioms under_near
#print axioms under_sharp
end Reciprocal
