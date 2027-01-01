import TorusGravitonCentralShell

/-! # A single projection combining the interference tests on disjoint shells -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Central
open LatticeCharge (Site)
open AntiWick.Infinite (End neutral Space AllMode AllOcc)
open Sample (Hilbert)
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {S T : Finset Site} {A B : End} {i : Site} {m n : ℕ}


open Escape (project)
open scoped Classical
variable {F : ℕ → Set AllOcc}

private theorem orth_shell {S T : Set AllOcc} {u v : Hilbert}
    (hd : Disjoint S T) (hu : project S u = u) (hv : project T v = v) :
    ⟪u,v⟫_ℂ = 0 := by
  have ht : project S v = 0 := by
    rw [← hv]
    refine Subtype.ext (lp.ext (funext fun μ => ?_))
    change (project S (project T v)).val μ = 0
    by_cases hμ : μ ∈ S
    · simp [Escape.project_apply,hμ,Set.disjoint_left.mp hd hμ]
    simp [Escape.project_apply,hμ]
  rw [← hu,Escape.project_inner,ht,inner_zero_right]

/-- Compression to F n of this fixed projection is the rank-one test
for v n whenever that vector has unit norm. -/
theorem patch (hd : ∀ n m, n ≠ m → Disjoint (F n) (F m)) (v : ℕ → Hilbert)
    (hv : ∀ n, project (F n) (v n) = v n) :
    ∃ P : End, IsSelfAdjoint P ∧ P * P = P ∧ ‖P‖ ≤ 1 ∧
      ∀ n, ‖v n‖ = 1 → ∀ w : Hilbert, project (F n) w = w →
        P w = TorusRead.effect (v n) w := by
  let U := Submodule.span ℂ (Set.range v)
  let V := U.topologicalClosure
  letI : CompleteSpace V := U.isClosed_topologicalClosure.completeSpace_coe
  refine ⟨V.starProjection,?_,?_,V.starProjection_norm_le,?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    exact fun u w => V.inner_starProjection_left_eq_right u w
  · refine ContinuousLinearMap.ext fun w => ?_
    exact Submodule.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem w)
  intro n hn w hw
  rw [TorusRead.effect_apply]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact V.smul_mem _ (U.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self n)))
  let u := w - ⟪v n,w⟫_ℂ • v n
  have ho (m : ℕ) : ⟪u,v m⟫_ℂ = 0 := by
    rw [show u = w - ⟪v n,w⟫_ℂ • v n from rfl,inner_sub_left,inner_smul_left]
    by_cases e : n = m
    · subst m
      rw [inner_self_eq_norm_sq_to_K,hn,inner_conj_symm]
      simp
    rw [orth_shell (hd n m e) hw (hv m),orth_shell (hd n m e) (hv n) (hv m),
      mul_zero,sub_zero]
  have hker : U ≤ LinearMap.ker (innerSL ℂ u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m,rfl⟩
    exact ho m
  have hk : V ≤ LinearMap.ker (innerSL ℂ u) :=
    U.topologicalClosure_minimal hker (ContinuousLinearMap.isClosed_ker (innerSL ℂ u))
  exact fun _ hz => hk hz

theorem patch_interference (hd : ∀ n m, n ≠ m → Disjoint (F n) (F m))
    (x y : ℕ → Hilbert) (hx : ∀ n, project (F n) (x n) = x n)
    (hy : ∀ n, project (F n) (y n) = y n) :
    ∃ P : End, IsSelfAdjoint P ∧ P * P = P ∧ ‖P‖ ≤ 1 ∧
      ∀ n, 0 < ‖x n+y n‖^2 → testGap P (x n) (y n) = testGap (interference (x n) (y n)) (x n) (y n) := by
  let v (n : ℕ) := superpose (x n) (y n)
  have hv : ∀ n, project (F n) (v n) = v n := by
    intro n
    unfold v superpose
    rw [map_smul,map_add,hx,hy]
  obtain ⟨P,hP,hi,hb,h⟩ := patch hd v hv
  refine ⟨P,hP,hi,hb,?_⟩
  intro n he
  have hn := superpose_unit he
  simp only [testGap,Sample.ev_eq,interference,← show v n = superpose (x n) (y n) from rfl,
    h n hn _ (hv n),h n hn _ (hx n),h n hn _ (hy n)]

#print axioms patch
#print axioms patch_interference

end ADM.Quantum.Osgood.Pair.Central
