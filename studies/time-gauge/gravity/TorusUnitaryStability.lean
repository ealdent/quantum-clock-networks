import TorusUnitaryDuhamel

/-! # Stability estimates with constant one for both time orientations -/
noncomputable section
namespace ADM.Quantum.TorusUnitary
open Set Filter
open scoped Topology InnerProductSpace NNReal ComplexConjugate
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 800000

namespace Path
attribute [local instance] realE
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open MeasureTheory
variable (A B : Path E) (κ s t : ℝ)

theorem generator_sub_norm :
    ‖A.generator κ t - B.generator κ t‖ = |κ| * ‖A.H t - B.H t‖ := by
  rw [generator,generator,← smul_sub,norm_smul,norm_mul,norm_neg,Complex.norm_I,
    one_mul,Complex.norm_real,Real.norm_eq_abs]

theorem insertion_bound (r : ℝ) :
    ‖A.insertion B κ s t r‖ ≤ |κ| * ‖A.H r - B.H r‖ := by
  let Z := A.generator κ r - B.generator κ r
  rw [← generator_sub_norm]
  calc
    _ ≤ ‖B.U κ r t * Z‖ * ‖A.U κ s r‖ := norm_mul_le _ _
    _ ≤ ‖B.U κ r t * Z‖ := mul_le_of_le_one_right (norm_nonneg _) (A.U_norm_le κ s r)
    _ ≤ ‖B.U κ r t‖ * ‖Z‖ := norm_mul_le _ _
    _ ≤ ‖Z‖ := mul_le_of_le_one_left (norm_nonneg _) (B.U_norm_le κ r t)

theorem comparison {K : ℝ} (h : ∀ r ∈ uIcc s t, ‖A.H r - B.H r‖ ≤ K) :
    ‖A.U κ s t - B.U κ s t‖ ≤ |κ| * K * |t-s| := by
  rw [duhamel]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun r hr =>
    (A.insertion_bound B κ s t r).trans
      (mul_le_mul_of_nonneg_left (h r (uIoc_subset_uIcc hr)) (abs_nonneg _))

theorem evolve_comparison {K : ℝ} (h : ∀ r ∈ uIcc s t, ‖A.H r - B.H r‖ ≤ K) (x : E) :
    ‖A.evolve κ s t x - B.evolve κ s t x‖ ≤ |κ| * K * |t-s| * ‖x‖ :=
  (A.U κ s t - B.U κ s t).le_of_opNorm_le (A.comparison B κ s t h) x

theorem integral_comparison :
    ‖A.U κ s t - B.U κ s t‖ ≤ |κ| * ∫ r in uIoc s t, ‖A.H r - B.H r‖ := by
  rw [duhamel,← integral_const_mul]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  have hl : Continuous (fun r => ‖A.insertion B κ s t r‖) :=
    Continuous.norm (f:=A.insertion B κ s t) (A.insertion_continuous B κ s t)
  have hr : Continuous (fun r => |κ| * ‖A.H r - B.H r‖) :=
    continuous_const.mul (Continuous.norm (f:=fun r => A.H r - B.H r) (A.continuous.sub B.continuous))
  exact integral_mono hl.integrableOn_uIoc hr.integrableOn_uIoc (A.insertion_bound B κ s t)

theorem interval_comparison {a b K : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (h : ∀ r ∈ Icc a b, ‖A.H r - B.H r‖ ≤ K) :
    ‖A.U κ s t - B.U κ s t‖ ≤ |κ| * K * (b-a) := by
  have hk : 0 ≤ K := (norm_nonneg (A.H s - B.H s)).trans (h s hs)
  have hlen : |t-s| ≤ b-a :=
    abs_sub_le_iff.mpr ⟨sub_le_sub ht.2 hs.1,sub_le_sub hs.2 ht.1⟩
  exact (A.comparison B κ s t (K:=K) (fun r hr => h r (uIcc_subset_Icc hs ht hr))).trans
    (mul_le_mul_of_nonneg_left hlen (mul_nonneg (abs_nonneg _) hk))

theorem U_agree (h : EqOn A.H B.H (uIcc s t)) : A.U κ s t = B.U κ s t := by
  have e := A.comparison B κ s t (K:=0) (fun r hr => by rw [h hr,sub_self,norm_zero])
  rw [mul_zero,zero_mul] at e
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm e (norm_nonneg _)))

#print axioms comparison
#print axioms integral_comparison
#print axioms interval_comparison
#print axioms U_agree

end Path
end ADM.Quantum.TorusUnitary
