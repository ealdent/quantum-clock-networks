import GowdySpectrumCompact
import GowdySpectrumGap
import GowdySpectrumCore

/-!
# Signed spectral resolution for arbitrary positive endpoints
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048


open Occupation
variable {s a t : ℝ} (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)

def basis (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) : HilbertBasis Balanced ℂ (↥fixed) :=
  if h : a < t then (strict hs ha ht h).eigenbasis
  else if h' : t < a then (strict hs ht ha h').eigenbasis
  else fixedBasis

def reading (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) : Balanced → ℝ :=
  if a < t then eigenvalue (accumulated hs ha ht)
  else if t < a then fun z => -eigenvalue (accumulated hs ht ha) z
  else fun _ => 0

theorem decomposition :
    Diagonal (accumulated hs ha ht).metricMean (basis hs ha ht) (reading hs ha ht) := by
  let A := accumulated hs ha ht
  refine ⟨A.metric_closed,fun x y => (A.metric_symmetric x y).symm,fun w => ?_⟩
  rcases lt_trichotomy a t with H | H | H
  · rw [basis,dif_pos H,reading,if_pos H]
    exact (strict hs ha ht H).eigen_graph w
  · subst t
    rw [equal_graph,reading,if_neg (lt_irrefl _),if_neg (lt_irrefl _),Complex.ofReal_zero,zero_smul]
  · rw [basis,dif_neg H.not_gt,dif_pos H,reading,if_neg H.not_gt,if_pos H]
    rw [reverse_graph hs ht ha,Complex.ofReal_neg,neg_smul,neg_neg]
    exact (strict hs ht ha H).eigen_graph w

theorem reading_finite (hne : t ≠ a) (B : ℝ) :
    {i | |reading hs ha ht i| ≤ B}.Finite := by
  rcases lt_or_gt_of_ne hne with H | H
  · simp only [reading,if_neg H.not_gt,if_pos H,abs_neg]
    exact finite_window hs ht ha H B
  · simp only [reading,if_pos H]
    exact finite_window hs ha ht H B

theorem spectral_domain (x : fixed) :
    x ∈ (accumulated hs ha ht).metricMean.domain ↔
    Summable fun w => ‖(reading hs ha ht w:ℂ) * ⟪basis hs ha ht w,x⟫_ℂ‖^2 :=
  (decomposition hs ha ht).domain x

theorem spectral_graph (x y : fixed) :
    (x,y) ∈ (accumulated hs ha ht).metricMean.graph ↔
    ∀ w, ⟪basis hs ha ht w,y⟫_ℂ = (reading hs ha ht w:ℂ) * ⟪basis hs ha ht w,x⟫_ℂ :=
  (decomposition hs ha ht).graph x y

theorem spectral_values (z : ℂ) :
    IsEigenvalue (accumulated hs ha ht).metricMean z ↔ ∃ w, (reading hs ha ht w:ℂ) = z :=
  (decomposition hs ha ht).eigenvalue_iff z

theorem pure_point (z : ℂ) :
    ¬ InResolvent (accumulated hs ha ht).metricMean z ↔
    IsEigenvalue (accumulated hs ha ht).metricMean z := by
  by_cases hne : t ≠ a
  · exact (decomposition hs ha ht).spectrum (reading_finite hs ha ht hne) z
  · have he := not_ne_iff.mp hne
    subst t
    refine ⟨fun hn => ?_,fun e r => r.not_eigen e⟩
    by_cases hz : z = 0
    · exact ⟨Physical.vacuum,vacuum_ne_zero,(equal_graph _ _ _ _).mpr (by rw [hz,zero_smul])⟩
    apply False.elim
    apply hn
    refine ⟨(-z)⁻¹ • ContinuousLinearMap.id ℂ (↥fixed),fun x y => ?_⟩
    rw [equal_graph,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply]
    constructor
    · intro e
      rw [e,zero_sub,←neg_smul,inv_smul_smul₀ (neg_ne_zero.mpr hz)]
    · intro e
      have h := congrArg (fun u : fixed => (-z) • u) e
      dsimp only at h
      rw [smul_inv_smul₀ (neg_ne_zero.mpr hz),neg_smul] at h
      exact (sub_eq_iff_eq_add.mp h).trans (neg_add_cancel _)

theorem compact_iff (hne : t ≠ a) (z : ℂ) :
    (∃ R : (↥fixed) →L[ℂ] (↥fixed), IsCompactOperator R ∧
      ∀ x y : fixed, (x,y) ∈ (accumulated hs ha ht).metricMean.graph ↔ R (y-z • x) = x) ↔
      ∀ w, (reading hs ha ht w:ℂ) ≠ z := by
  rw [(decomposition hs ha ht).compact_alternative (reading_finite hs ha ht hne),
    spectral_values,not_exists]

#print axioms decomposition
#print axioms reading_finite
#print axioms spectral_domain
#print axioms spectral_graph
#print axioms spectral_values
#print axioms pure_point
#print axioms compact_iff
end ADM.Gowdy.Operator.Spectrum
