import CoherentTaylorBase
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space

/-! # Dimensionless coherent amplitudes and flat phase measure -/
noncomputable section
namespace ADM.Quantum.AntiWick
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open Bargmann (coherentCoeff mono weight weight_pos)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 900000

abbrev Fock (ι : Type) := ↥(ℓ²(Multiset ι, ℂ))

def basis (ι : Type) : HilbertBasis (Multiset ι) ℂ (Fock ι) :=
  ⟨LinearIsometryEquiv.refl ℂ _⟩

/-- Lebesgue measure divided by π per complex mode. -/
def area (ι : Type) [Fintype ι] : Measure (ι → ℂ) :=
  ENNReal.ofReal ((Real.pi ^ Fintype.card ι)⁻¹) • volume

variable {ι : Type} [Fintype ι]

theorem area_real (E : Set (ι → ℂ)) :
    (area ι).real E = volume.real E / Real.pi ^ Fintype.card ι := by
  rw [area,Measure.real_def,Measure.real_def,Measure.smul_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),mul_comm,div_eq_mul_inv]

theorem area_lt_top {E : Set (ι → ℂ)} (hE : volume E ≠ ⊤) : area ι E < ⊤ := by
  rw [area,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hE)

instance : SigmaFinite (area ι) := by
  exact ⟨⟨⟨spanningSets volume, fun _ => trivial,
    fun n => area_lt_top (measure_spanningSets_lt_top volume n).ne, iUnion_spanningSets volume⟩⟩⟩

theorem area_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : (ι → ℂ) → V) :
    (∫ z, f z ∂area ι) = ((π ^ Fintype.card ι)⁻¹) • (∫ z, f z) := by
  rw [area,integral_smul_measure,ENNReal.toReal_ofReal (by positivity)]

variable [DecidableEq ι]

def phi (μ : Multiset ι) (z : ι → ℂ) : ℂ :=
  ↑(Real.exp (-(∑ i, ‖z i‖^2)/2)) * coherentCoeff μ z

def matrix (f : (ι → ℂ) → ℝ) (μ ν : Multiset ι) : ℂ :=
  ∫ z, phi μ z * (f z : ℂ) * conj (phi ν z) ∂area ι

theorem phi_continuous (μ : Multiset ι) : Continuous (phi μ) := by
  have h : Continuous (coherentCoeff μ) :=
    (Bargmann.coherentCoeff_smooth μ).continuous.comp
      (show Continuous (fun z : ι → ℂ => ((0,z) : Bargmann.Phase ι)) from
        continuous_const.prodMk continuous_id)
  unfold phi
  fun_prop

theorem mono_prod (μ : Multiset ι) (z : ι → ℂ) :
    mono μ z = ∏ i, z i ^ μ.count i := by
  rw [mono,Finset.prod_multiset_map_count]
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
  simp [Multiset.count_eq_zero_of_notMem (show i ∉ μ by simpa using hi)]

theorem phi_squared (μ : Multiset ι) (z : ι → ℂ) :
    ‖phi μ z‖^2 = Real.exp (-(∑ i, ‖z i‖^2)) *
      ∏ i, (‖z i‖^2)^μ.count i / ((μ.count i).factorial:ℝ) := by
  rw [phi,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,← Real.exp_nat_mul,
    show (↑(2:ℕ) : ℝ) * (-(∑ i, ‖z i‖^2)/2) = -(∑ i, ‖z i‖^2) by push_cast; ring,
    coherentCoeff,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    mono_prod,norm_prod,← Finset.prod_pow,Finset.prod_div_distrib,weight,
    Real.sq_sqrt (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)]
  congr 2
  exact Finset.prod_congr rfl fun i _ => by rw [norm_pow,← pow_mul,← pow_mul,mul_comm]

#print axioms area_real
#print axioms phi_squared

end ADM.Quantum.AntiWick
