import TorusAntiWickMonomial

/-! # Global isometric monomial representation for arbitrary mode sets -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open Bargmann (coherentCoeff mono weight weight_pos)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 900000

open ProbabilityTheory

variable {κ : Type} [DecidableEq κ]

theorem matrix_one (μ ν : Multiset κ) :
    matrix (fun _ => 1) μ ν = if μ = ν then 1 else 0 := by
  let s := μ.toFinset ∪ ν.toFinset
  let e : ↥s ↪ κ := Function.Embedding.subtype (· ∈ s)
  obtain ⟨a,ha⟩ := supported μ e fun i hi =>
    ⟨⟨i,Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hi)⟩,rfl⟩
  obtain ⟨b,hb⟩ := supported ν e fun i hi =>
    ⟨⟨i,Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hi)⟩,rfl⟩
  have h := matrix_marginal e (fun _ => 1) measurable_const a b
  rw [matrix_finite (ι:=↥s),AntiWick.matrix_one] at h
  rw [← ha,← hb]
  simp only [(Multiset.map_injective e.injective).eq_iff]
  exact h

theorem coeff_mem (μ : Multiset κ) : MemLp (fun z => conj (coeff μ z)) 2 (law κ) := by
  have hm : Measurable (fun z => conj (coeff μ z)) :=
    continuous_star.measurable.comp (coeff_measurable μ)
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  simp only [Complex.norm_conj]
  have h := matrix_one μ μ
  simp only [matrix,Complex.ofReal_one,mul_one,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,integral_complex_ofReal,if_true] at h
  by_contra hn
  simp [integral_undef hn] at h

def mode (μ : Multiset κ) : Lp ℂ 2 (law κ) := (coeff_mem μ).toLp _

theorem mode_ae (μ : Multiset κ) : ∀ᵐ z ∂law κ, mode μ z = conj (coeff μ z) :=
  (coeff_mem μ).coeFn_toLp

theorem modes_orthonormal (κ : Type) [DecidableEq κ] :
    Orthonormal ℂ (mode (κ:=κ)) := by
  rw [orthonormal_iff_ite]
  intro μ ν
  rw [L2.inner_def,← matrix_one,matrix]
  refine integral_congr_ae ?_
  filter_upwards [mode_ae μ,mode_ae ν] with z hm hn
  rw [hm,hn,RCLike.inner_apply]
  simp [mul_comm]

def analyze (κ : Type) [DecidableEq κ] :
    Fock κ →ₗᵢ[ℂ] Lp ℂ 2 (law κ) :=
  (modes_orthonormal κ).orthogonalFamily.linearIsometry

theorem analyze_sum (x : Fock κ) :
    HasSum (fun μ : Multiset κ => x μ • mode μ) (analyze κ x) :=
  (modes_orthonormal κ).orthogonalFamily.hasSum_linearIsometry x

theorem analyze_basis (μ : Multiset κ) : analyze κ (basis κ μ) = mode μ := by
  have h : basis κ μ = lp.single 2 μ (1 : ℂ) := (basis κ).repr_self μ
  rw [h,analyze,OrthogonalFamily.linearIsometry_apply_single,
    LinearIsometry.toSpanSingleton_apply,one_smul]

#print axioms matrix_one
#print axioms modes_orthonormal
#print axioms analyze_basis

end ADM.Quantum.AntiWick.Infinite
