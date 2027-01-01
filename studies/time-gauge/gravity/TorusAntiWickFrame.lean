import TorusAntiWickOrtho
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Resolution of identity on unrestricted particle space -/
noncomputable section
namespace ADM.Quantum.AntiWick
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open Bargmann (coherentCoeff mono weight weight_pos)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 900000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem packet_ae (x : Fock ι) (t : Finset (Multiset ι)) :
    ∀ᵐ z ∂area ι, (∑ μ ∈ t, x μ • mode μ : Lp ℂ 2 (area ι)) z =
      ∑ μ ∈ t, x μ * conj (phi μ z) := by
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ 2 (area ι)] with z hz
    rw [Finset.sum_empty]
    exact hz
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [ih,Lp.coeFn_add (x i • mode i) (∑ μ ∈ s, x μ • mode μ),
      Lp.coeFn_smul (x i) (mode i), mode_ae i] with z h he hs hp
    simp only [he,Pi.add_apply,hs,Pi.smul_apply,hp,h,smul_eq_mul]

theorem point_sum (x : Fock ι) (z : ι → ℂ) :
    HasSum (fun μ : Multiset ι => x μ * conj (phi μ z)) ⟪coherent z,x⟫_ℂ := by
  simpa only [RCLike.inner_apply,coherent_apply] using
    lp.hasSum_inner (𝕜:=ℂ) (coherent z) x

theorem analyze_ae (x : Fock ι) :
    ∀ᵐ z ∂area ι, analyze ι x z = ⟪coherent z,x⟫_ℂ := by
  have ht : Tendsto (fun t : Finset (Multiset ι) => ∑ μ ∈ t, x μ • mode μ)
      atTop (𝓝 (analyze ι x)) := analyze_sum x
  obtain ⟨t,he,ha⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae'
  filter_upwards [ha,ae_all_iff.mpr (fun n => packet_ae x (t n))] with z hz hp
  exact tendsto_nhds_unique hz (((point_sum x z).comp he).congr'
    (Eventually.of_forall fun n => (hp n).symm))

theorem resolution (x y : Fock ι) :
    (∫ z, ⟪x,coherent z⟫_ℂ * ⟪coherent z,y⟫_ℂ ∂area ι) = ⟪x,y⟫_ℂ := by
  rw [← (analyze ι).inner_map_map x y,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [analyze_ae x,analyze_ae y] with z hx hy
  rw [hx,hy,RCLike.inner_apply]
  simp [mul_comm]

theorem resolution_sq (x : Fock ι) :
    (∫ z, ‖⟪coherent z,x⟫_ℂ‖^2 ∂area ι) = ‖x‖^2 := by
  have he := resolution x x
  have e (z : ι → ℂ) : ⟪x,coherent z⟫_ℂ * ⟪coherent z,x⟫_ℂ =
      ((‖⟪coherent z,x⟫_ℂ‖^2:ℝ) : ℂ) := by
    rw [mul_comm,← inner_conj_symm x (coherent z),Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp_rw [e] at he
  rw [integral_complex_ofReal,inner_self_eq_norm_sq_to_K] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact he

#print axioms analyze_ae
#print axioms resolution
#print axioms resolution_sq

end ADM.Quantum.AntiWick
