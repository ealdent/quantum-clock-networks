import ModularTime.Inverse

/-! A certificate for Lipschitz recovery. Frequencies can be mixed with
arbitrary nonnegative weights, including a continuous distribution. -/
namespace ModularTime.Stability
open Set Filter Topology Metric MeasureTheory
noncomputable section
variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U : E × ℝ → F} {G : F} {t : E} {W : Set E} {K : Set ℝ}
  {A Q : F →L[ℝ] ℝ} {R : F →L[ℝ] E} {P : E →L[ℝ] E}
  {B : E × ℝ → V}

omit [CompleteSpace F] in
theorem compact_test (k : IsCompact K) (w : IsCompact W) (u : ContDiff ℝ 2 U)
    (b : Differentiable ℝ B) (cost : ∀ z, ‖B z‖^2 ≤ Q (U z))
    (fixed : ∀ s ∈ W, P (s-t) = s-t)
    (zero : ∀ x ∈ K, B (t,x) = 0 → R (U (t,x)) = 0 ∧
      (∀ v : E × ℝ, fderiv ℝ B (t,x) v = 0 → v.1 = 0 → v = 0) ∧
      (∀ v : E × ℝ, R (fderiv ℝ U (t,x) v) = A (U (t,x)) • P v.1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ W, ∀ x ∈ K, ‖R (U (s,x))-A (U (s,x)) • (s-t)‖ ≤
      C * (‖s-t‖^2 + Q (U (s,x))) := by
  let f := fun z : E × ℝ => R (U z) - A (U z) • P (z.1-t)
  let g := fun z : E × ℝ => (z.1-t,B z)
  have cf : ContDiff ℝ 2 f := by unfold f;fun_prop
  have cg : Differentiable ℝ g := by unfold g;fun_prop
  have e (z : E × ℝ) (mem : z ∈ W ×ˢ K) (h : g z = 0) :
      f z = 0 ∧ HasFDerivAt f (0 : E × ℝ →L[ℝ] E) z ∧ Function.Injective (fderiv ℝ g z) := by
    rcases z with ⟨s,x⟩
    obtain ⟨st,y⟩ : s-t = 0 ∧ B (s,x) = 0 := Prod.mk.inj h
    have l := sub_eq_zero.mp st
    subst s
    obtain ⟨c,j,m⟩ := zero x mem.2 y
    refine ⟨by simp [f,c],?_,?_⟩
    · have v := (u.differentiable (by norm_num) (t,x)).hasFDerivAt
      have d := (hasFDerivAt_fst (𝕜 := ℝ) (p := (t,x))).sub_const t
      have H := (R.hasFDerivAt.comp (t,x) v).sub
        ((A.hasFDerivAt.comp (t,x) v).smul (P.hasFDerivAt.comp (t,x) d))
      convert H using 1
      apply ContinuousLinearMap.ext
      intro w
      simp [m]
    · have d := (hasFDerivAt_fst (𝕜 := ℝ) (p := (t,x))).sub_const t
      have dg := (d.prodMk (b (t,x)).hasFDerivAt).fderiv
      unfold g
      rw [dg]
      intro u v eq
      have z := congrArg Prod.fst eq
      have y := congrArg Prod.snd eq
      apply sub_eq_zero.mp
      exact j (u-v) (by rw [map_sub];exact sub_eq_zero.mpr y) (sub_eq_zero.mpr z)
  obtain ⟨C,c,l⟩ := compare (w.prod k) cf cg e
  refine ⟨C,c,?_⟩
  intro s hs x hx
  have v := l (s,x) ⟨hs,hx⟩
  simp only [f,g,fixed s hs,Prod.norm_def] at v
  refine v.trans (mul_le_mul_of_nonneg_left ?_ c.le)
  rcases le_total ‖s-t‖ ‖B (s,x)‖ with he|he
  · rw [max_eq_right he]
    exact (cost _).trans (le_add_of_nonneg_left (sq_nonneg _))
  rw [max_eq_left he]
  exact le_add_of_nonneg_right ((sq_nonneg _).trans (cost _))

theorem certificate (k : IsCompact K) (w : IsCompact W) (u : ContDiff ℝ 2 U)
    (q : Q G = 0) (b : Differentiable ℝ B) (cost : ∀ z, ‖B z‖^2 ≤ Q (U z))
    (far : ∀ s ∈ W, s ≠ t → ∃ D : F →L[ℝ] ℝ, 0 < D G ∧
      ∀ x ∈ K, Q (U (s,x)) = 0 → D (U (s,x)) = 0)
    (a : 0 < A G) (r : R G = 0) (fixed : ∀ s ∈ W, P (s-t) = s-t)
    (zero : ∀ x ∈ K, B (t,x) = 0 → R (U (t,x)) = 0 ∧
      (∀ v : E × ℝ, fderiv ℝ B (t,x) v = 0 → v.1 = 0 → v = 0) ∧
      (∀ v : E × ℝ, R (fderiv ℝ U (t,x) v) = A (U (t,x)) • P v.1)) :
    ∃ L : ℝ, 0 < L ∧ ∀ s ∈ W, bound U G t K s L := by
  obtain ⟨C,c,l⟩ := compact_test k w u b cost fixed zero
  exact inverse k w u.continuous q (fun z => (sq_nonneg _).trans (cost z)) far a r c l

end
end ModularTime.Stability
