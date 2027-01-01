import HalfDilationLaw
import HalfDilationDensity
import HalfDilationGenerator

/-! # A unitary identification of the variance Hilbert space with log coordinates -/
noncomputable section
namespace ADM.Quantum.HalfFock.Dilation
open MeasureTheory Set Filter Polynomial
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 235000

abbrev Weighted := Lp ℂ 2 μ

def pull (f : ℝ → ℂ) (x : ℝ) : ℂ := (weight x : ℂ) * f (Real.exp x)

theorem pull_sq (f : ℝ → ℂ) (x : ℝ) :
    ‖pull f x‖^2 = weight x ^ 2 • ‖f (Real.exp x)‖^2 := by
  rw [pull,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,smul_eq_mul]

theorem pull_mem_iff (f : ℝ → ℂ) (hf : Measurable f) :
    MemLp f 2 μ ↔ MemLp (pull f) 2 volume := by
  have hm : Measurable (pull f) := by unfold pull weight amp; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable,
    memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable,law_integrable]
  simp only [pull_sq]

theorem poly_mem (p : ℂ[X]) : MemLp (fun t : ℝ => p.eval (t:ℂ)) 2 μ :=
  (pull_mem_iff _ (p.continuous.comp Complex.continuous_ofReal).measurable).mpr (raw_mem p)

theorem pull_mem (v : Weighted) : MemLp (pull v) 2 volume :=
  (pull_mem_iff v (Lp.stronglyMeasurable v).measurable).mp (Lp.memLp v)

def encode (v : Weighted) : H := (pull_mem v).toLp _

theorem encode_ae (v : Weighted) : ⇑(encode v) =ᵐ[volume] pull v := (pull_mem v).coeFn_toLp

theorem norm_weighted (v : Weighted) : ‖v‖^2 = ∫ t : ℝ, ‖v t‖^2 ∂μ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← integral_complex_ofReal]
  refine (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) v).symm.trans ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    dsimp only
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (v t)

def chart : Weighted →ₗᵢ[ℂ] H where
  toFun := encode
  map_add' a b := by
    apply Lp.ext
    filter_upwards [encode_ae (a+b),encode_ae a,encode_ae b,Lp.coeFn_add (encode a) (encode b),
      (exp_ae_eq _ _).mp (Lp.coeFn_add a b)] with x h i j k l
    rw [h,k,Pi.add_apply,i,j,pull,l,Pi.add_apply,mul_add]
    rfl
  map_smul' z a := by
    apply Lp.ext
    filter_upwards [encode_ae (z • a),encode_ae a,Lp.coeFn_smul z (encode a),
      (exp_ae_eq _ _).mp (Lp.coeFn_smul z a)] with x h i k l
    simp only [RingHom.id_apply,h,k,Pi.smul_apply,i,pull,l,smul_eq_mul,mul_left_comm]
  norm_map' v := by
    change ‖encode v‖ = ‖v‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_square,norm_weighted,law_integral]
    apply integral_congr_ae
    filter_upwards [encode_ae v] with x h
    rw [h,pull_sq]

def represented (p : ℂ[X]) : Weighted := (poly_mem p).toLp _

theorem represented_ae (p : ℂ[X]) : ⇑(represented p) =ᵐ[μ] fun t => p.eval (t:ℂ) :=
  (poly_mem p).coeFn_toLp

theorem chart_rep (p : ℂ[X]) : chart (represented p) = J p := by
  apply Lp.ext
  filter_upwards [encode_ae (represented p),(exp_ae_eq _ _).mp (represented_ae p),
    J_ae p] with x h k e
  change encode (represented p) x = _
  rw [h,pull,k,e]
  rfl

theorem chart_onto : Function.Surjective chart := by
  intro x
  refine J_dense.induction_on x (p:=fun y => y ∈ Set.range chart)
    chart.isometry.isClosedEmbedding.isClosed_range ?_
  exact fun p => ⟨represented p,chart_rep p⟩

def logChart : Weighted ≃ₗᵢ[ℂ] H := LinearIsometryEquiv.ofSurjective chart chart_onto

def WJ : ℂ[X] →ₗ[ℂ] Weighted := logChart.symm.toLinearEquiv.toLinearMap.comp J

theorem logChart_WJ (p : ℂ[X]) : logChart (WJ p) = J p := logChart.apply_symm_apply (J p)

theorem WJ_ae (p : ℂ[X]) : ⇑(WJ p) =ᵐ[μ] fun t => p.eval (t:ℂ) := by
  have h : WJ p = represented p := logChart.injective ((logChart_WJ p).trans (chart_rep p).symm)
  rw [h]
  exact represented_ae p

theorem WJ_inj : Function.Injective WJ := logChart.symm.injective.comp J_inj

theorem WJ_dense : DenseRange WJ :=
  logChart.symm.surjective.denseRange.comp J_dense logChart.symm.continuous

#print axioms logChart
#print axioms WJ_ae
#print axioms WJ_inj
#print axioms WJ_dense
end ADM.Quantum.HalfFock.Dilation
