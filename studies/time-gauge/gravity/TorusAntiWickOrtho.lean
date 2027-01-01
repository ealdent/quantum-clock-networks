import TorusAntiWickState
import TorusAntiWickMoments
import TorusAntiWickRotate

/-! # Coherent resolution on the occupation basis -/
noncomputable section
namespace ADM.Quantum.AntiWick
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open Bargmann (coherentCoeff mono weight weight_pos)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 900000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem count_read (i : ι) (μ : Multiset ι) :
    (μ.map (fun j => if i = j then (1:ℝ) else 0)).sum = (μ.count i : ℝ) := by
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons j μ ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih]
    by_cases hij : i = j
    · subst j; simp [add_comm]
    · simp [hij]

theorem matrix_one (μ ν : Multiset ι) :
    matrix (fun _ => 1) μ ν = if μ = ν then 1 else 0 := by
  split_ifs with h
  · subst ν
    simp only [matrix,Complex.ofReal_one,mul_one,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,integral_complex_ofReal,unit_diagonal]
  · by_contra hn
    refine h (Multiset.ext.mpr fun i => ?_)
    have he := selection (w:=fun j => if i = j then (1:ℝ) else 0) (fun _ _ => rfl) hn
    rw [count_read,count_read] at he
    exact_mod_cast he

theorem phi_mem (μ : Multiset ι) : MemLp (fun z => conj (phi μ z)) 2 (area ι) := by
  have h : Continuous (fun z => conj (phi μ z)) := continuous_star.comp (phi_continuous μ)
  rw [memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable]
  simp only [Complex.norm_conj]
  exact phi_sq_integrable μ

def mode (μ : Multiset ι) : Lp ℂ 2 (area ι) := (phi_mem μ).toLp _

theorem mode_ae (μ : Multiset ι) : ∀ᵐ z ∂area ι, mode μ z = conj (phi μ z) :=
  (phi_mem μ).coeFn_toLp

theorem modes_orthonormal (ι : Type) [Fintype ι] [DecidableEq ι] :
    Orthonormal ℂ (mode (ι:=ι)) := by
  rw [orthonormal_iff_ite]
  intro μ ν
  rw [L2.inner_def,← matrix_one,matrix]
  refine integral_congr_ae ?_
  filter_upwards [mode_ae μ,mode_ae ν] with z hm hn
  rw [hm,hn,RCLike.inner_apply]
  simp [mul_comm]

def analyze (ι : Type) [Fintype ι] [DecidableEq ι] :
    Fock ι →ₗᵢ[ℂ] Lp ℂ 2 (area ι) :=
  (modes_orthonormal ι).orthogonalFamily.linearIsometry

theorem analyze_sum (x : Fock ι) :
    HasSum (fun μ : Multiset ι => x μ • mode μ) (analyze ι x) :=
  (modes_orthonormal ι).orthogonalFamily.hasSum_linearIsometry x

#print axioms matrix_one
#print axioms modes_orthonormal
#print axioms analyze_sum

end ADM.Quantum.AntiWick
