import Formal.ClockBinarySignMatrix

/-!
Choose the positive spectral subspace, reject the negative
one and toss a fair coin on the kernel. The last choice
makes the decision equivariant under exchange of labels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinarySign
open Readout Resonance Register Offset Apparatus Grouped

open Reservoir BinaryStates Selection
open scoped ComplexConjugate
variable {Z J : Type} [Fintype Z] [Fintype J] [DecidableEq J]
variable {A T U : Operator Z} {D : Mat Z} {a : ℝ} {v : Z → ℂ}

def value (a : ℝ) := if 0 < a then (1:ℝ) else if a < 0 then 0 else 1/2

theorem interval (a : ℝ) : 0 ≤ value a ∧ value a ≤ 1 := by
  unfold value;split_ifs <;> norm_num

theorem reverse (a : ℝ) : value (-a) = 1-value a := by
  rcases lt_trichotomy a 0 with b|b|b <;> unfold value <;> split_ifs <;> linarith

variable (B : Reservoir.Basis A J)

def test : Operator Z where
  toFun u := synth B (fun j => (value (B.energy j):ℂ) * component B u j)
  map_add' u v := by
    rw [← map_add]
    apply congrArg (synth B)
    funext j
    simp [Reservoir.component,Family.coefficients,dot_add_r,mul_add]
  map_smul' c u := by
    rw [← map_smul]
    apply congrArg (synth B)
    funext j
    simp [Reservoir.component,Family.coefficients,dot_scale_r,mul_left_comm]

theorem coord (v : Z → ℂ) (j : J) :
    component B (test B v) j = (value (B.energy j):ℂ) * component B v j :=
  B.toFamily.component _ j

theorem statistics (v : Z → ℂ) :
    mean (test B) v = ∑ j, value (B.energy j) * Complex.normSq (component B v j) := by
  rw [mean,← parseval B,dot,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [coord,mul_left_comm,← Complex.normSq_eq_conj_mul_self,Complex.re_ofReal_mul,
    Complex.ofReal_re]

theorem effect : Effect (test B) := by
  constructor
  · intro u v
    rw [← parseval B,← parseval B (test B u),dot,dot]
    refine sum_congr rfl fun j _ => ?_
    rw [coord,coord,map_mul,Complex.conj_ofReal];ring
  · intro u
    rw [statistics]
    exact sum_nonneg fun _ _ =>
      mul_nonneg (interval _).1 (Complex.normSq_nonneg _)
  intro u
  have r := norm_synth B (component B u)
  rw [Reservoir.decode] at r
  rw [statistics,r,weight]
  exact sum_le_sum fun _ _ => mul_le_of_le_one_left (Complex.normSq_nonneg _) (interval _).2

theorem acts (g : Eigen A a v) : test B v = (value a:ℂ) • v := by
  apply Grouped.coeff_eq B
  intro j
  have p := diagonalize B v j
  rw [show A v = _ from g,
    show component B ((a:ℂ) • v) j = (a:ℂ) * component B v j from dot_scale_r ..] at p
  rw [coord,show component B ((value a:ℂ) • v) j = (value a:ℂ) * component B v j from dot_scale_r ..]
  by_cases e : component B v j = 0
  · rw [e,mul_zero,mul_zero]
  have q := Complex.ofReal_injective (mul_right_cancel₀ e p)
  rw [q]

end ClockNetwork.BinarySign
