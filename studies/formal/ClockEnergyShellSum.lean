import Formal.ClockEnergyShellCross

/-!
For orthogonal components of masses p_i q_i, a phase
change can influence a binary measurement by at most
the sum of the unmatched products p_i q_j.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EnergyShell
open Readout Resonance Register Offset Apparatus Grouped

open Selection Witness BinaryStates
open scoped ComplexConjugate
variable {X Y K Z I : Type} [Fintype X] [Fintype Y] [Fintype K] [Fintype Z] [Fintype I]
variable {T : Operator Z} {u v : Z → ℂ} {φ ψ : K → ℂ}

def UnitPhases (φ : K → ℂ) := ∀ i, ‖φ i‖ = 1
def phased (w : K → Z → ℂ) (φ : K → ℂ) := ∑ i, φ i • w i

omit [Fintype K] in
theorem unit_cancel (p : UnitPhases φ) (i : K) : φ i * conj (φ i) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,p i,one_pow,Complex.ofReal_one]

theorem expand (T : Operator Z) (w : K → Z → ℂ) (φ : K → ℂ) :
    mean T (phased w φ) =
      ∑ i, ∑ j, (φ j * conj (φ i) * dot (w i) (T (w j))).re := by
  rw [mean,phased,dot_sum_left]
  simp only [map_sum,dot_sum_r,map_smul,dot_scale_r,
    dot_scale_l,Complex.re_sum,mul_assoc]

theorem budget (a b : K → ℝ) :
    (∑ i, ∑ j, if i=j then (0:ℝ) else (a i*b j+a j*b i)/2) =
      (∑ i, a i)*(∑ i, b i) - ∑ i, a i*b i := by
  have eq (i j : K) : (if i=j then (0:ℝ) else (a i*b j+a j*b i)/2) =
      (a i*b j+a j*b i)/2 - if i=j then a i*b i else 0 := by
    by_cases g : i=j
    · subst j;ring_nf;simp
    simp [g]
  simp only [eq,sum_sub_distrib,sum_ite_eq,mem_univ,if_true,← sum_div,sum_add_distrib,
    ← mul_sum,← sum_mul]
  ring

theorem cap (g : Effect T) {a b : K → ℝ} {w : K → Z → ℂ}
    (r : ∀ i, 0 ≤ a i) (s : ∀ i, 0 ≤ b i)
    (n : ∀ i, weight (w i) = a i*b i)
    (o : ∀ i j, i ≠ j → dot (w i) (w j) = 0)
    (p : UnitPhases φ) (q : UnitPhases ψ) :
    |mean T (phased w φ) - mean T (phased w ψ)| ≤
      (∑ i, a i)*(∑ i, b i) - ∑ i, a i*b i := by
  rw [expand,expand,← sum_sub_distrib,← budget]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  split
  · subst j
    simp only [unit_cancel p,unit_cancel q,sub_self,abs_zero,le_refl]
  next h =>
    exact varied g (o i j h) (n i) (n j) (r i) (r j) (s i) (s j)
      (by simp [p i,p j]) (by simp [q i,q j])

end ClockNetwork.EnergyShell
