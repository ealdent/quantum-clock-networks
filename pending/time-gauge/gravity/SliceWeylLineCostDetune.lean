import SliceWeylLineCostCut

/-! # Uniform finite-time leakage into a forbidden line on a fixed energy window -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Line.Cost
open Filter MeasureTheory WaveSharp
open Quantum.AntiWick.Infinite (neutral)
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

/-- The neutral-sector sum has no zero denominator. Terms from charged occupations
are harmless because every input coefficient at such an index vanishes. -/
def detuning (freq : ℝ) (μ ν : Occ) : ℝ := 2 / |freq + total μ - total ν|

def budget (freq B : ℝ) : ℝ :=
  ∑ μ ∈ window B, ∑ ν ∈ window B, detuning freq μ ν

variable {r : ℚ} {A : Pair.Op Space} {T : ℝ} {v : Space}

private theorem matrix_le (hA : ‖A‖ ≤ 1) {x y : Space} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖⟪x,A y⟫_ℂ‖ ≤ 1 := by
  have h : ‖A y‖ ≤ 1 := (A.le_opNorm y).trans (mul_le_one₀ hA (norm_nonneg _) hy)
  exact (norm_inner_le_norm _ _).trans (mul_le_one₀ hx (norm_nonneg _) h)

theorem single_bound (hr : ¬∃ m : ℤ, r = 2*(m:ℚ)) (hT : 0 < T)
    (hA : ‖A‖ ≤ 1) (hu : ‖v‖ = 1) (hv : toAmbient v ∈ neutral) (μ ν : Occ) :
    ‖coefficient (r:ℝ) A (component v μ) (component v ν) T‖ ≤ detuning r μ ν / T := by
  have hp : 0 ≤ detuning r μ ν / T := by unfold detuning; positivity
  by_cases hm : charge μ = 0
  · by_cases hn : charge ν = 0
    · have ha : (r:ℝ) + total μ - total ν ≠ 0 :=
        fun h => hr (Parity.rational_gap hn hm (by linarith))
      have hb := matrix_le hA ((comp_norm v μ).trans hu.le) ((comp_norm v ν).trans hu.le)
      rw [eigen_formula (component_flow v μ) (component_flow v ν),oscillation ha,
        norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT,
        norm_mul,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
        detuning,div_eq_mul_inv _ T,mul_comm _ T⁻¹]
      have hh (t : ℝ) : ‖phase t - 1‖ ≤ 2 := by
        simpa only [phase_norm,norm_one,one_add_one_eq_two] using norm_sub_le (phase t) 1
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        ((mul_le_of_le_one_right (norm_nonneg _) hb).trans (hh _)) (abs_nonneg _)
    · rw [charged_zero hv hn]
      simpa [coefficient] using hp
  · rw [charged_zero hv hm]
    simpa [coefficient] using hp

private theorem expand (G : Space → ℂ) (hadd : ∀ x y, G (x+y) = G x + G y)
    (f : Occ → Space) (s : Finset Occ) :
    G (∑ μ ∈ s, f μ) = ∑ μ ∈ s, G (f μ) := by
  induction s using Finset.induction_on with
  | empty =>
    have hh := hadd 0 0
    rw [add_zero] at hh
    rw [Finset.sum_empty,Finset.sum_empty]
    exact add_left_cancel (hh.symm.trans (add_zero _).symm)
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,hadd,ih]

theorem low_bound (hr : ¬∃ m : ℤ, r = 2*(m:ℚ)) (hT : 0 < T)
    (hA : ‖A‖ ≤ 1) (hu : ‖v‖ = 1) (hv : toAmbient v ∈ neutral) (B : ℝ) :
    ‖coefficient (r:ℝ) A (low B v) (low B v) T‖ ≤ budget r B / T := by
  rw [low,expand (fun x => coefficient r A x _ T) (fun x y => add_left _ _ x y _ _),
    budget,Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  rw [expand (fun y => coefficient r A _ y T) (fun x y => add_right _ _ _ x y _),
    Finset.sum_div]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun ν _ => single_bound hr hT hA hu hv μ ν)

#print axioms single_bound
#print axioms low_bound
end ADM.Slice.Tidal.Fock.Line.Cost
