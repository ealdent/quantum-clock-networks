import LapseFirstBounds

/-! # A uniform first derivative estimate with no spatial regularity of the density -/
noncomputable section
namespace ADM.LapseShell.First
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {l m : R} (P : Patch l m)

def FirstTest (p : R) (B : ℝ) :=
  Uniform p B ∧ ∀ i, Uniform (chart.d i p) B

theorem gradient_bound (i : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Cap.UnitField) (N : ℕ),
      Uniform (chart.d i (aggregate (squared P) (Cap.smear a) N)) (N*C) := by
  obtain ⟨w,_,hw⟩ := uniform P.w
  obtain ⟨v,hv,hv'⟩ := uniform (speed (rotor P.b) i)
  obtain ⟨b,hb,hb'⟩ := rest_bound (squared P) i
  have := ceiling_nonneg (rotor P.b) P.i P.e
  refine ⟨b + v*(16*w^2*ceiling (rotor P.b) P.i P.e),by positivity,fun a N x => ?_⟩
  rw [aggregate,map_pair,map_pair]
  simp only [grad_probe]
  rw [pair_add,pair_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_neg]
  have h₂ := main_bound P hw (dominated a) x N
  refine (add_le_add (hb' _ (Cap.smear_cs a) N x)
    (mul_le_mul (hv' x) h₂ (abs_nonneg _) hv)).trans_eq ?_
  ring

theorem all_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Cap.UnitField) (N : ℕ),
      FirstTest (aggregate (squared P) (Cap.smear a) N) (N*C) := by
  obtain ⟨b,hb,hb'⟩ := value_bound (squared P)
  choose v hv hv' using gradient_bound P
  have ht : 0 ≤ ∑ i, v i := sum_nonneg fun i _ => hv i
  refine ⟨b + ∑ i, v i,add_nonneg hb ht,fun a N => ⟨fun x => ?_,fun i x => ?_⟩⟩
  · exact (hb' _ (Cap.smear_cs a) N x).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht) (by positivity))
  · have hi : v i ≤ ∑ j, v j := single_le_sum (fun j _ => hv j) (mem_univ i)
    exact (hv' i a N x).trans
      (mul_le_mul_of_nonneg_left (hi.trans (le_add_of_nonneg_left hb)) (by positivity))

#print axioms gradient_bound
#print axioms all_bounds

end ADM.LapseShell.First
