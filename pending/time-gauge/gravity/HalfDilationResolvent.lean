import HalfDilationGenerator
import HalfDilationDensity
import Mathlib.Analysis.Normed.Operator.Completeness

/-! # A dense resolvent range on the polynomial core
For C = t∂ₜ + (1−t)/2, (1−2C)tⁿ = tⁿ⁺¹−2ntⁿ.
This triangular relation puts all positive powers in the range.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Dilation
open MeasureTheory Set Filter Polynomial
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 240000

def shift : ℂ[X] →ₗ[ℂ] H := J - (2:ℂ) • J.comp corrected

theorem shift_apply (p : ℂ[X]) : shift p = J p - (2:ℂ) • J (corrected p) := rfl

theorem shift_pow (n : ℕ) :
    shift (X^n) = J (X^(n+1)) - (2*(n:ℂ)) • J (X^n) := by
  rw [shift_apply,← map_smul J,← map_smul J,← map_sub J,← map_sub J]
  apply congrArg J
  rw [corrected_apply,euler_pow,smul_add,smul_smul,smul_smul,
    show (2:ℂ) * (1/2) = 1 by norm_num,one_smul,sub_mul,one_mul,pow_succ']
  abel

theorem shift_dense : DenseRange shift := by
  let K := LinearMap.range shift
  have he : Kᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro y hy
    rw [Submodule.mem_bot]
    refine powers_total 1 y ?_
    intro n
    have e (k : ℕ) : ⟪y,J (X^(k+1))⟫_ℂ = (2*(k:ℂ)) * ⟪y,J (X^k)⟫_ℂ := by
      have h := (K.mem_orthogonal' y).mp hy _ ⟨X^k,rfl⟩
      rwa [shift_pow,inner_sub_right,inner_smul_right,sub_eq_zero] at h
    rw [Nat.add_comm]
    induction n with
    | zero => rw [e,Nat.cast_zero,mul_zero,zero_mul]
    | succ n ih => rw [e (n+1),ih,mul_zero]
  intro x
  change x ∈ closure (K : Set H)
  rw [← Submodule.topologicalClosure_coe,← K.orthogonal_orthogonal_eq_closure,he,
    Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

theorem shift_bound (p : ℂ[X]) : ‖J p‖ ≤ ‖shift p‖ := by
  have e := (U_generator p).inner ℂ (U_generator p)
  simp only [LinearIsometryEquiv.inner_map_map,U_zero] at e
  have h := e.unique (hasDerivAt_const (0:ℝ) ⟪J p,J p⟫_ℂ)
  rw [← inner_conj_symm (J (corrected p)) (J p)] at h
  have k : (⟪J p,J (corrected p)⟫_ℂ).re = 0 := by
    have he := congrArg Complex.re h
    rw [Complex.add_re,Complex.conj_re,Complex.zero_re] at he
    linarith
  have he : RCLike.re ((2:ℂ) * ⟪J p,J (corrected p)⟫_ℂ) = 0 := by
    change ((2:ℂ) * ⟪J p,J (corrected p)⟫_ℂ).re = 0
    rw [two_mul,Complex.add_re,k,zero_add]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [shift_apply,norm_sub_sq (𝕜:=ℂ),inner_smul_right,he,mul_zero,sub_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem shift_inverse :
    ∃ T : H →L[ℂ] H, ∀ p, T (shift p) = J p := by
  have hi : Function.Injective shift := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    have h := shift_bound p
    rw [hp,norm_zero,norm_le_zero_iff] at h
    exact J_inj (h.trans (map_zero J).symm)
  let K := LinearMap.range shift
  let e := LinearEquiv.ofInjective shift hi
  let S : K →L[ℂ] H := (J.comp e.symm.toLinearMap).mkContinuous 1 (by
    intro x
    obtain ⟨p,rfl⟩ := e.surjective x
    change ‖J (e.symm (e p))‖ ≤ 1*‖shift p‖
    rw [LinearEquiv.symm_apply_apply,one_mul]
    exact shift_bound p)
  have hd : DenseRange K.subtypeL := by
    intro w
    apply closure_mono _ (shift_dense w)
    rintro _ ⟨p,rfl⟩
    exact ⟨e p,rfl⟩
  refine ⟨S.extend K.subtypeL hd K.subtypeₗᵢ.isometry.isUniformInducing, fun p => ?_⟩
  change S.extend _ _ _ (K.subtypeL (e p)) = _
  rw [ContinuousLinearMap.extend_eq]
  change J (e.symm (e p)) = _
  rw [LinearEquiv.symm_apply_apply]

def coreGraph : Submodule ℂ (H × H) := LinearMap.range (J.prod (J.comp corrected))
def graph := coreGraph.topologicalClosure

theorem graph_core (p : ℂ[X]) : (J p,J (corrected p)) ∈ graph :=
  coreGraph.le_topologicalClosure ⟨p,rfl⟩

theorem graph_induction {x y : H} (h : (x,y) ∈ graph)
    {C : H × H → Prop} (hc : IsClosed {v | C v})
    (hp : ∀ p, C (J p,J (corrected p))) : C (x,y) := by
  refine closure_minimal (s:=(coreGraph : Set (H × H))) ?_ hc h
  rintro _ ⟨p,rfl⟩
  exact hp p

theorem graph_resolvent (v : H) : ∃ x y : H, (x,y) ∈ graph ∧ x - (2:ℂ) • y = v := by
  obtain ⟨T,hT⟩ := shift_inverse
  refine ⟨T v,(2:ℂ)⁻¹ • (T v-v),?_,?_⟩
  · refine shift_dense.induction_on v (p:=fun w => (T w,(2:ℂ)⁻¹ • (T w-w)) ∈ graph)
      (coreGraph.isClosed_topologicalClosure.preimage
        (T.continuous.prodMk (continuous_const.smul (T.continuous.sub continuous_id)))) ?_
    intro p
    rw [hT,shift_apply,sub_sub_cancel,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
    exact graph_core _
  · rw [smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0),sub_sub_cancel]

#print axioms shift_dense
#print axioms shift_bound
#print axioms graph_resolvent
end ADM.Quantum.HalfFock.Dilation
