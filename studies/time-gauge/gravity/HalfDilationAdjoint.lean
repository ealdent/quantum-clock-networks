import HalfDilationCore

/-! # The self-adjoint corrected dilation
Differentiating translated tests gives the converse adjoint identity
on the entire graph, including all nonpolynomial domain vectors.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Dilation
open MeasureTheory Set Filter Polynomial
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000

theorem U_move (s : ℝ) (v w : H) : ⟪v,U s w⟫_ℂ = ⟪U (-s) v,w⟫_ℂ := by
  rw [← (U (-s)).inner_map_map v (U s w),U_add,neg_add_cancel,U_zero]

private theorem scalar_deriv {x y : H}
    (h : ∀ u v, (u,v) ∈ graph → ⟪u,y⟫_ℂ + ⟪v,x⟫_ℂ = 0)
    (p : ℂ[X]) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ⟪J p,U s x⟫_ℂ) ⟪J p,U t y⟫_ℂ t := by
  have e := ((U_deriv p (-t)).scomp t (hasDerivAt_id' t).neg).inner ℂ (hasDerivAt_const t x)
  have he := h _ _ (graph_U (-t) (graph_core p))
  simp only [Function.comp_apply,neg_smul,one_smul,inner_zero_right,zero_add,
    inner_neg_left] at e
  simp_rw [U_move,eq_neg_of_add_eq_zero_left he]
  exact e

theorem skew_adjoint (x y : H) :
    (x,y) ∈ graph ↔ ∀ u v, (u,v) ∈ graph → ⟪u,y⟫_ℂ + ⟪v,x⟫_ℂ = 0 := by
  refine ⟨fun h _ _ h' => deriv_skew (graph_hasDerivAt h') (graph_hasDerivAt h),fun h => ?_⟩
  have he (t : ℝ) : (∫ s in (0:ℝ)..t, U s y) = U t x - x := by
    apply ext_inner_left ℂ
    intro w
    refine J_dense.induction_on w (p:=fun u => ⟪u,(∫ s in (0:ℝ)..t, U s y)⟫_ℂ =
      ⟪u,U t x-x⟫_ℂ) (isClosed_eq (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const)) ?_
    intro p
    have k := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => scalar_deriv h p s)
      (((continuous_const (y:=J p)).inner (𝕜:=ℂ) (U_continuous y)).intervalIntegrable 0 t)
    have a := (innerSL ℂ (J p)).intervalIntegral_comp_comm (μ:=volume)
      ((U_continuous y).intervalIntegrable 0 t)
    simp only [innerSL_apply] at a
    rw [inner_sub_right,← a,k,U_zero]
  apply (core_iff x y).mpr
  simpa only [U_zero] using deriv_of_integral he 0

def operatorCore : Submodule ℂ (H × H) :=
  LinearMap.range (J.prod ((-Complex.I) • J.comp corrected))
def operatorGraph := operatorCore.topologicalClosure

theorem operator_iff (x y : H) : (x,y) ∈ operatorGraph ↔ (x,Complex.I • y) ∈ graph := by
  constructor
  · intro h
    have hc : IsClosed {v : H × H | (v.1,Complex.I • v.2) ∈ graph} :=
      coreGraph.isClosed_topologicalClosure.preimage
        (continuous_fst.prodMk (continuous_const.smul continuous_snd))
    refine closure_minimal (s:=(operatorCore : Set (H × H))) ?_ hc h
    rintro _ ⟨p,rfl⟩
    change (J p,Complex.I • (-Complex.I) • J (corrected p)) ∈ graph
    rw [smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
    exact graph_core _
  · intro h
    have he : (x,(-Complex.I) • Complex.I • y) ∈ operatorGraph := by
      refine graph_induction h (C:=fun v => (v.1,(-Complex.I) • v.2) ∈ operatorGraph)
        (operatorCore.isClosed_topologicalClosure.preimage
          (continuous_fst.prodMk (continuous_const.smul continuous_snd))) ?_
      exact fun p => operatorCore.le_topologicalClosure ⟨p,rfl⟩
    rwa [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] at he

theorem operator_generator (x y : H) :
    (x,y) ∈ operatorGraph ↔ HasDerivAt (fun s => U s x) (Complex.I • y) 0 :=
  (operator_iff x y).trans (core_iff x _)

theorem operator_unique {x y z : H} (h : (x,y) ∈ operatorGraph)
    (k : (x,z) ∈ operatorGraph) : y = z :=
  smul_right_injective _ Complex.I_ne_zero
    (graph_unique ((operator_iff _ _).mp h) ((operator_iff _ _).mp k))

theorem operator_selfadjoint (x y : H) :
    (x,y) ∈ operatorGraph ↔ ∀ u v, (u,v) ∈ operatorGraph → ⟪u,y⟫_ℂ = ⟪v,x⟫_ℂ := by
  rw [operator_iff,skew_adjoint]
  constructor
  · intro h u v hv
    have e := h u _ ((operator_iff u v).mp hv)
    rw [inner_smul_left,inner_smul_right,Complex.conj_I,neg_mul,← sub_eq_add_neg,
      ← mul_sub] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left Complex.I_ne_zero)
  · intro h u v hv
    have k : (u,(-Complex.I) • v) ∈ operatorGraph := by
      rw [operator_iff,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
      exact hv
    rw [inner_smul_right,h u _ k,inner_smul_left,map_neg,Complex.conj_I,neg_neg,
      ← mul_assoc,Complex.I_mul_I,neg_one_mul,neg_add_cancel]

#print axioms skew_adjoint
#print axioms operator_generator
#print axioms operator_unique
#print axioms operator_selfadjoint
end ADM.Quantum.HalfFock.Dilation
